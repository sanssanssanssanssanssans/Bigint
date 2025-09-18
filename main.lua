-- BigInt.lua  (Luau)
-- RADIX = 10^6 (한 블록에 6자리)
-- support: fromString, tostring, add, sub, mul (schoolbook + karatsuba)

local RADIX = 1000000
local RADIX_POW = 6

local BigInt = {}
BigInt.__index = BigInt

local function trimDigits(d)
	while #d > 1 and d[#d] == 0 do
		table.remove(d)
	end
	return d
end

local function cmpAbs(a, b)
	if #a ~= #b then
		return (#a < #b) and -1 or 1
	end
	for i = #a, 1, -1 do
		if a[i] < b[i] then return -1 end
		if a[i] > b[i] then return 1 end
	end
	return 0
end

local function addAbs(a, b)
	local n = math.max(#a, #b)
	local res = {}
	local carry = 0
	for i = 1, n do
		local ai = a[i] or 0
		local bi = b[i] or 0
		local s = ai + bi + carry
		if s >= RADIX then
			res[i] = s - RADIX
			carry = 1
		else
			res[i] = s
			carry = 0
		end
	end
	if carry > 0 then
		table.insert(res, carry)
	end
	return trimDigits(res)
end

local function subAbs(a, b)
	local res = {}
	local borrow = 0
	for i = 1, #a do
		local ai = a[i]
		local bi = b[i] or 0
		local s = ai - bi - borrow
		if s < 0 then
			s = s + RADIX
			borrow = 1
		else
			borrow = 0
		end
		res[i] = s
	end
	return trimDigits(res)
end

local function shiftLeft(a, k)
	if (k or 0) <= 0 then
		local copy = {}
		for i = 1, #a do copy[i] = a[i] end
		return copy
	end
	local res = {}
	for i = 1, k do res[i] = 0 end
	for i = 1, #a do res[k + i] = a[i] end
	return res
end

local function schoolbookMul(a, b)
	local n = #a
	local m = #b
	local res = {}
	for i = 1, n + m do res[i] = 0 end
	for i = 1, n do
		local carry = 0
		local ai = a[i]
		for j = 1, m do
			local idx = i + j - 1
			local cur = res[idx] + ai * b[j] + carry
			res[idx] = cur % RADIX
			carry = math.floor(cur / RADIX)
		end
		res[i + m] = res[i + m] + carry
	end
	return trimDigits(res)
end

local KARATSUBA_CUTOFF = 32 

local function karatsubaMul(a, b)
	if #a < #b then a, b = b, a end
	if #b == 0 then return {0} end
	if #b <= KARATSUBA_CUTOFF or #a <= KARATSUBA_CUTOFF then
		return schoolbookMul(a, b)
	end

	local n = math.floor(#a / 2)

	local a_low = {}
	for i = 1, math.min(n, #a) do a_low[i] = a[i] end
	local a_high = {}
	for i = n + 1, #a do a_high[i - n] = a[i] end

	local b_low = {}
	for i = 1, math.min(n, #b) do b_low[i] = b[i] end
	local b_high = {}
	for i = n + 1, #b do b_high[i - n] = b[i] end

	a_low = trimDigits(a_low)
	a_high = trimDigits(a_high)
	b_low = trimDigits(b_low)
	b_high = trimDigits(b_high)

	local z0 = karatsubaMul(a_low, b_low)
	local z2 = karatsubaMul(a_high, b_high)
	local sumA = addAbs(a_low, a_high)
	local sumB = addAbs(b_low, b_high)
	local z1 = karatsubaMul(sumA, sumB)

	z1 = subAbs(z1, z2)
	z1 = subAbs(z1, z0)
	
	local res = addAbs(z0, shiftLeft(z1, n))
	res = addAbs(res, shiftLeft(z2, 2 * n))
	return trimDigits(res)
end
function BigInt.new(sign, digits)
	local d = digits or {0}
	trimDigits(d)
	local obj = { sign = (sign == true), digits = d }
	setmetatable(obj, BigInt)
	if #obj.digits == 1 and obj.digits[1] == 0 then obj.sign = false end
	return obj
end

function BigInt.fromString(s)
	if type(s) ~= "string" then error("fromString expects string") end
	local sign = false
	if s:sub(1, 1) == "-" then
		sign = true
		s = s:sub(2)
	end
	if s == "" then error("invalid string") end
	local digits = {}
	for i = #s, 1, -RADIX_POW do
		local l = math.max(1, i - RADIX_POW + 1)
		local chunk = s:sub(l, i)
		table.insert(digits, tonumber(chunk))
	end
	return BigInt.new(sign, digits)
end

function BigInt:__tostring()
	local parts = {}
	if self.sign and not ( #self.digits == 1 and self.digits[1] == 0 ) then
		table.insert(parts, "-")
	end
	table.insert(parts, tostring(self.digits[#self.digits]))
	for i = #self.digits - 1, 1, -1 do
		table.insert(parts, string.format("%0"..RADIX_POW.."d", self.digits[i]))
	end
	return table.concat(parts)
end

function BigInt:add(other)
	if self.sign == other.sign then
		return BigInt.new(self.sign, addAbs(self.digits, other.digits))
	else
		local cmp = cmpAbs(self.digits, other.digits)
		if cmp == 0 then
			return BigInt.new(false, {0})
		elseif cmp > 0 then -- |self| > |other|
			return BigInt.new(self.sign, subAbs(self.digits, other.digits))
		else
			return BigInt.new(other.sign, subAbs(other.digits, self.digits))
		end
	end
end

function BigInt:sub(other)
	local negB = BigInt.new(not other.sign, other.digits)
	return self:add(negB)
end

function BigInt:mul(other)
	if (#self.digits == 1 and self.digits[1] == 0) or (#other.digits == 1 and other.digits[1] == 0) then
		return BigInt.new(false, {0})
	end
	local ad = self.digits
	local bd = other.digits
	local prod = karatsubaMul(ad, bd)
	return BigInt.new(self.sign ~= other.sign, prod)
end

function BigInt.__add(a, b) return a:add(b) end
function BigInt.__sub(a, b) return a:sub(b) end
function BigInt.__mul(a, b) return a:mul(b) end
function BigInt.__tostring(a) return BigInt.__tostring(a) end

function BigInt.fromNumber(n)
	local sign = false
	if n < 0 then sign = true; n = -n end
	n = math.floor(n + 0.5)
	local digits = {}
	while n > 0 do
		table.insert(digits, n % RADIX)
		n = math.floor(n / RADIX)
	end
	if #digits == 0 then digits = {0} end
	return BigInt.new(sign, digits)
end

return {
	BigInt = BigInt,
	fromString = BigInt.fromString,
	fromNumber = BigInt.fromNumber,
}
