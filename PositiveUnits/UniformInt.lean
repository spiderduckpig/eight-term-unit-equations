module

/-!
# Integer bounds for four dual frequencies

Everything in this module is ordinary kernel-reducible natural number
arithmetic. The proof of soundness uses the same functions on variable
inputs. The numerical instances are isolated in UniformChecks.
-/

@[expose] public section
set_option autoImplicit false
namespace PositiveUnits.Uniform.Cert

def prec : Nat := 10^18
def unit : Nat := 10^8
def den : Nat := 10^6

def search (x y e : Nat) : Nat → Nat → Nat
  | 0, lo => lo
  | n+1, lo =>
    let t := lo + 2^n
    search x y e n (if y*t^e ≤ x then t else lo)

/-- Certified lower and upper endpoints for a rational power.
The fallback cases keep the checker sound even outside the search range. -/
def down (a b p e : Nat) : Nat :=
  let x := a^p*unit^e
  let y := b^p
  let t := search x y e 30 0
  if y*t^e ≤ x then t else 0

def up (a b p e : Nat) : Nat :=
  let x := a^p*unit^e
  let y := b^p
  let t := search x y e 30 0 + 1
  if x ≤ y*t^e then t else x+1

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def binom (n i : Nat) := fac n / (fac i * fac (n-i))

def speed (n i j k : Nat) :=
  2 + 3*i + 210*j + 2282*k + 16254*(n-i-j-k)

def coeff (n i j k : Nat) :=
  binom n i * binom (n-i) j * binom (n-i-j) k *
    985^i * 402^j * 385^k * 228^(n-i-j-k)

def floorMass (n i j k : Nat) :=
  2 * coeff n i j k * prec / (2000^n * speed n i j k)

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

def grid (n : Nat) (f : Nat → Nat → Nat) :=
  total (fun i => total (fun j => total (fun k =>
    f (speed n i j k) (floorMass n i j k)) (n-i-j+1)) (n-i+1)) (n+1)

def width : Nat → Nat
  | 0 => 297
  | 1 => 3143
  | _ => 17212

def num : Nat → Nat
  | 0 => 114459
  | 1 => 439358
  | _ => 444951

def input (f : Nat → Nat) := total (fun i => num i * f (width i)) 3

def low := grid 15 (fun _ w => w)
def high (n : Nat) := grid n (fun _ w => w+1)
def dual := grid 15 (fun s w => (w+1) * up s 256 1 8)
def mixed := grid 15 (fun s w => w * input (fun x => down (s*x) (128*(s+2*x)) 1 8))
def shifted := grid 15 (fun s w => (w+1) * input (fun x => up (s*x) (128*(s+2*x)) 17 128))
def first := input (fun x => up x 128 1 8)
def second := input (fun x => input (fun y => up (x*y) (128*(x+y)) 1 8))

end PositiveUnits.Uniform.Cert
