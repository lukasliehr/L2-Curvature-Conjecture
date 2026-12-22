import Curvature.Initial.Cap.Outer.Bounds

/-!
# Cartesian arrays occurring in the exterior bounds

Lemma `st:fd096-3:outer-integrals`. The two sides of Tag enumerate
the lapse and normal, and the trace and projected second form. A
word records zero, one or two derivative slots. The masks retain
precisely the listed rows, filling all other positions by zero in
a common Euclidean array.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Parabolic.Graph (Field)
open Sobolev (directional)
open Angular (Sphere)
open RicciCoordinates (Mat)
open CapArea (Frame)
open Inversion (Seed)

abbrev Word := Option (Dir × Option Dir)
abbrev Row := Tag × Word
abbrev Array := EuclideanSpace ℝ Row

def slots : Word → List Dir
  | none => []
  | some (i,none) => [i]
  | some (i,some j) => [i,j]

theorem slots_length (w : Word) : (slots w).length ≤ 2 := by
  rcases w with _|⟨i,_|j⟩ <;> simp [slots]

abbrev lapse : Tag := .inl none
abbrev normal (i : I) : Tag := .inl (some i)
abbrev trace : Tag := .inr none
abbrev theta (i j : I) : Tag := .inr (some (i,j))

def inV : Row → Bool
  | (.inl _,none) => true
  | (.inl _,some (.inr _,none)) => true
  | (.inl (some _),some (.inr _,some (.inr _))) => true
  | _ => false

def inF : Row → Bool
  | (.inl _,some (.inl _,_)) => true
  | (.inr _,none) => true
  | (.inr _,some (.inl _,none)) => true
  | (.inr none,some (.inl _,some (.inl _))) => true
  | (.inr (some _),some (.inr _,none)) => true
  | (.inr (some _),some (.inl _,some (.inr _))) => true
  | _ => false

variable {w : Sphere}
def component (f : Pair → Output) (a : Tag) (z : Pair) : ℝ := f z a

def read (b : Frame w) (f : Pair → Output) (r : Row) (x : X) :=
  test b (slots r.2) f (x,w.val) r.1

def V (b : Frame w) (f : Pair → Output) (x : X) : Array :=
  WithLp.toLp 2 fun r => if inV r then read b f r x - read b (reference 1) r x else 0

def F (b : Frame w) (f : Pair → Output) (x : X) : Array :=
  WithLp.toLp 2 fun r => if inF r then read b f r x else 0

theorem read_component {f : Pair → Output} (hf : ContDiffOn ℝ ∞ f Ω) (b : Frame w)
    (r : Row) (x : X) :
    read b f r x = test b (slots r.2) (component f r.1) (x,w.val) :=
  (post (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Tag => ℝ) r.1)
    hf ((slots r.2).map (direction b)) (mem x w)).symm

theorem smooth_component {f : Pair → Output} (hf : ContDiffOn ℝ ∞ f Ω) (a : Tag) :
    ContDiffOn ℝ ∞ (component f a) Ω := (contDiffOn_pi.mp hf) a

theorem smooth_read {f : Pair → Output} (hf : ContDiffOn ℝ ∞ f Ω) (b : Frame w)
    (r : Row) : ContDiff ℝ ∞ (read b f r) :=
  (contDiff_pi.mp (smooth_slice (smooth hf ((slots r.2).map (direction b))) w)) r.1

theorem smooth_F {f : Pair → Output} (hf : ContDiffOn ℝ ∞ f Ω) (b : Frame w) :
    ContDiff ℝ ∞ (F b f) := by
  refine (contDiff_piLp 2).mpr fun r => ?_
  by_cases he : inF r = true
  · simpa only [F,PiLp.toLp_apply,if_pos he] using! smooth_read hf b r
  simp only [F,PiLp.toLp_apply,if_neg he]
  exact contDiff_const

theorem read_le (b : Frame w) (f : Pair → Output) {r : Row} (hr : inF r = true) (x : X) :
    |read b f r x| ≤ ‖F b f x‖ := by
  have he := PiLp.norm_apply_le (F b f x) r
  simpa only [F,PiLp.toLp_apply,if_pos hr,Real.norm_eq_abs] using he

theorem frozen_zero {M : Mat 3} (hM : M ∈ admissible) (b : Frame w)
    {r : Row} (hr : inF r = true) (x : X) : read b (reference M) r x = 0 := by
  rcases r with ⟨a|a,l⟩
  · rcases l with _|⟨i|i,j⟩
    · simp [inF] at hr
    · let g := fun y : X => State.output (State.constant M (Coercivity.radial y).val)
      have hg : ContDiffOn ℝ ∞ (fun z : Pair => g z.2) Ω := reference_smooth hM
      have he : ∀ l : List Dir, test b (.inl i :: l) (reference M) (x,w.val) = 0 :=
        fun l => constant_spatial hg b i l x
      cases j with
      | none => exact congrFun (he []) (.inl a)
      | some j => exact congrFun (he [j]) (.inl a)
    · simp [inF] at hr
  · have he : component (reference M) (.inr a) = fun _ => 0 :=
      funext fun _ => State.constant_zero _ _ _
    have hz (v : List Pair) : directional v (fun _ => (0:ℝ)) = 0 := by
      induction v with
      | nil => rfl
      | cons i l ih => funext z; rw [directional,ih]; simp
    rw [read_component (reference_smooth hM)]
    change test b (slots l) (component (reference M) (.inr a)) _ = _
    rw [he,test,hz]
    rfl

variable {G k : Field} {u : Seed} {C η : ℝ}

def arrayCost (C : ℝ) := (Fintype.card Row:ℝ) * C

theorem arrayCost_nonneg (hc : 0 ≤ C) : 0 ≤ arrayCost C :=
  mul_nonneg (Nat.cast_nonneg _) hc

theorem Compare.V_bound (h : Compare G k u C η) (hc : 0 ≤ C) (hη : 0 ≤ η)
    (b : Frame w) {x : X} (hx : x ∈ region) :
    ‖V b (actual G k u) x‖ ≤ arrayCost C * η := by
  rw [arrayCost,mul_assoc]
  refine Parabolic.Interior.Mixed.norm_le _ fun r => ?_
  simp only [V,PiLp.toLp_apply]
  split
  · exact (norm_le_pi_norm (_ - _) r.1).trans (h.flat b x hx (slots r.2) (slots_length _))
  rw [norm_zero]
  exact mul_nonneg hc hη

theorem Compare.F_bound (h : Compare G k u C η) (hG : ∀ x, G x ∈ admissible)
    (hc : 0 ≤ C) (hη : 0 ≤ η) (b : Frame w) {x : X} (hx : x ∈ region) :
    ‖F b (actual G k u) x‖ ≤ arrayCost C * η * weight x := by
  rw [arrayCost,mul_assoc,mul_assoc]
  refine Parabolic.Interior.Mixed.norm_le _ fun r => ?_
  simp only [F,PiLp.toLp_apply]
  split
  · rename_i hr
    rw [← sub_zero (read b _ _ _),← frozen_zero (hG x) b hr x]
    have hb := h.frozen b x hx (slots r.2) (slots_length _)
    rw [mul_assoc] at hb
    exact (norm_le_pi_norm (_ - _) r.1).trans hb
  rw [norm_zero]
  exact mul_nonneg hc (mul_nonneg hη (weight_pos x).le)

end Curvature.Initial.Cap.Outer
