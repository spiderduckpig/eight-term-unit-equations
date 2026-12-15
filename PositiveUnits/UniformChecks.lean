module
public import PositiveUnits.UniformInt

/-!
# Kernel computations for the four-frequency bounds

The identities below evaluate the finite sums used in the moment bounds.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
namespace PositiveUnits.Uniform.Cert

theorem first_eq : first = 160376525149077 := by decide +kernel
theorem second_eq : second = 140711560098011895398 := by decide +kernel
theorem low_eq : low = 106653309633766 := by decide +kernel
theorem high_eq : high 15 = 106653309634582 := by decide +kernel
theorem next_eq : high 16 = 93704794868092 := by decide +kernel
-- A fresh reduction for each i keeps the peak kernel cache small.
private def row (f : Nat → Nat → Nat) (i : Nat) :=
  total (fun j => total (fun k =>
    f (speed 15 i j k) (floorMass 15 i j k)) (15-i-j+1)) (15-i+1)

private theorem rows (f : Nat → Nat → Nat) :
    grid 15 f = 0 + row f 0 + row f 1 + row f 2 + row f 3 + row f 4 +
      row f 5 + row f 6 + row f 7 + row f 8 + row f 9 +
      row f 10 + row f 11 + row f 12 + row f 13 + row f 14 +
      row f 15 := by rfl

private def dualFn := (fun (s w : Nat) => (w+1) * up s 256 1 8)

private theorem dual_0 : row dualFn 0 = 253887239975135104 := by decide +kernel
private theorem dual_1 : row dualFn 1 = 3973030093682666556 := by decide +kernel
private theorem dual_2 : row dualFn 2 = 29210779933509887588 := by decide +kernel
private theorem dual_3 : row dualFn 3 = 134034317094131139983 := by decide +kernel
private theorem dual_4 : row dualFn 4 = 430028005918124949073 := by decide +kernel
private theorem dual_5 : row dualFn 5 = 1024322665086973885855 := by decide +kernel
private theorem dual_6 : row dualFn 6 = 1877606043360203457768 := by decide +kernel
private theorem dual_7 : row dualFn 7 = 2709661405654225170364 := by decide +kernel
private theorem dual_8 : row dualFn 8 = 3125592643925087087697 := by decide +kernel
private theorem dual_9 : row dualFn 9 = 2912493112612769216609 := by decide +kernel
private theorem dual_10 : row dualFn 10 = 2211971246425699838781 := by decide +kernel
private theorem dual_11 : row dualFn 11 = 1384010483430703206143 := by decide +kernel
private theorem dual_12 : row dualFn 12 = 725969640565743138629 := by decide +kernel
private theorem dual_13 : row dualFn 13 = 328568476668420755433 := by decide +kernel
private theorem dual_14 : row dualFn 14 = 135052250285749296766 := by decide +kernel
private theorem dual_15 : row dualFn 15 = 83754451486947409006 := by decide +kernel

theorem dual_eq : dual = 17116502439781946241355 := by
  change grid 15 dualFn = _
  rw [rows,dual_0,dual_1,dual_2,dual_3,dual_4,dual_5,
    dual_6,dual_7,dual_8,dual_9,dual_10,dual_11,
    dual_12,dual_13,dual_14,dual_15]

private def mixedFn := (fun (s w : Nat) => w * input (fun x => down (s*x) (128*(s+2*x)) 1 8))

private theorem mixed_0 : row mixedFn 0 = 200603183344674834355681 := by decide +kernel
private theorem mixed_1 : row mixedFn 1 = 3165799594884024899768779 := by decide +kernel
private theorem mixed_2 : row mixedFn 2 = 23488388483869659640494908 := by decide +kernel
private theorem mixed_3 : row mixedFn 3 = 108843867463075427019844112 := by decide +kernel
private theorem mixed_4 : row mixedFn 4 = 352977561848763315242979225 := by decide +kernel
private theorem mixed_5 : row mixedFn 5 = 850747617034762439174180045 := by decide +kernel
private theorem mixed_6 : row mixedFn 6 = 1579841109620905587411686380 := by decide +kernel
private theorem mixed_7 : row mixedFn 7 = 2313105783930266372843979049 := by decide +kernel
private theorem mixed_8 : row mixedFn 8 = 2711571647072587995168255572 := by decide +kernel
private theorem mixed_9 : row mixedFn 9 = 2572873461227417800542629267 := by decide +kernel
private theorem mixed_10 : row mixedFn 10 = 1994164316246442896079851750 := by decide +kernel
private theorem mixed_11 : row mixedFn 11 = 1276221984721974302469441135 := by decide +kernel
private theorem mixed_12 : row mixedFn 12 = 685795534385859946160661486 := by decide +kernel
private theorem mixed_13 : row mixedFn 13 = 317764838416020576656080260 := by decide +kernel
private theorem mixed_14 : row mixedFn 14 = 133115863742082440598396194 := by decide +kernel
private theorem mixed_15 : row mixedFn 15 = 83519843324291093576400075 := by decide +kernel

theorem mixed_eq : mixed = 15007398220296548552319003918 := by
  change grid 15 mixedFn = _
  rw [rows,mixed_0,mixed_1,mixed_2,mixed_3,mixed_4,mixed_5,
    mixed_6,mixed_7,mixed_8,mixed_9,mixed_10,mixed_11,
    mixed_12,mixed_13,mixed_14,mixed_15]

private def shiftedFn := (fun (s w : Nat) => (w+1) * input (fun x => up (s*x) (128*(s+2*x)) 17 128))

private theorem shifted_0 : row shiftedFn 0 = 206235627897804290765898 := by decide +kernel
private theorem shifted_1 : row shiftedFn 1 = 3253976487726427728649271 := by decide +kernel
private theorem shifted_2 : row shiftedFn 2 = 24136400400302456087476922 := by decide +kernel
private theorem shifted_3 : row shiftedFn 3 = 111812401640709722232593487 := by decide +kernel
private theorem shifted_4 : row shiftedFn 4 = 362469809429836628789550830 := by decide +kernel
private theorem shifted_5 : row shiftedFn 5 = 873227064086863927114171840 := by decide +kernel
private theorem shifted_6 : row shiftedFn 6 = 1620658800894266107039290073 := by decide +kernel
private theorem shifted_7 : row shiftedFn 7 = 2371135138144809421258715234 := by decide +kernel
private theorem shifted_8 : row shiftedFn 8 = 2776937601732964053027188582 := by decide +kernel
private theorem shifted_9 : row shiftedFn 9 = 2631495981418757207063954451 := by decide +kernel
private theorem shifted_10 : row shiftedFn 10 = 2035933508258672861623274768 := by decide +kernel
private theorem shifted_11 : row shiftedFn 11 = 1299585609150440154144947269 := by decide +kernel
private theorem shifted_12 : row shiftedFn 12 = 695719650352789985296555277 := by decide +kernel
private theorem shifted_13 : row shiftedFn 13 = 320632917790732234373890490 := by decide +kernel
private theorem shifted_14 : row shiftedFn 14 = 133321227755709193775970499 := by decide +kernel
private theorem shifted_15 : row shiftedFn 15 = 82413053613759780939499756 := by decide +kernel

theorem shifted_eq : shifted = 15342939376786237964786494647 := by
  change grid 15 shiftedFn = _
  rw [rows,shifted_0,shifted_1,shifted_2,shifted_3,shifted_4,shifted_5,
    shifted_6,shifted_7,shifted_8,shifted_9,shifted_10,shifted_11,
    shifted_12,shifted_13,shifted_14,shifted_15]

end PositiveUnits.Uniform.Cert
