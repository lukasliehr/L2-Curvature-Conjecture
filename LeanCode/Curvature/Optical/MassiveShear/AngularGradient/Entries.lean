import Curvature.Optical.MassiveShear.AngularGradient.Product
import Curvature.Optical.MassiveShear.AngularGradient.Section
import Curvature.Optical.MassiveShear.Residual.Statement

/-!
# The entries of the source of the residual block

For `st:fd116-2:angular-gradient`. The components of a source along a cut are finitely many real
functions times fixed vectors of the fibre. Each function has a bound of order `-1/2`, and its `L²`
norm is bounded by the same constant and by one comparison function `F`, which is only square
integrable over the face. The two norms of the solution on the cut follow.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open CutTrace (Weak Coefficient multiplierCost multiplierCost_nonneg)
open Heat.Parameter (Time)
open Massive (W₂ block₂ Covector)
open Massive.Graph (graphCost graphCost_one)
open Sharp (X)
open Sharp.Frame (Word)
open Transverse (Sized)

namespace AngularGradient

/-- A continuous function with the bound `b` of order `-1/2`, whose `L²` norm is at most
`b+a‖F‖₂`. -/
structure Entry (F r : X → ℝ) (a b : ℝ) : Prop where
  weak : Weak (-(1/2)) r b
  weight : 0 ≤ a
  square : eLpNorm r 2 volume ≤ ENNReal.ofReal b + ENNReal.ofReal a * eLpNorm F 2 volume

namespace Entry

variable {F r r' : X → ℝ} {a b a' b' : ℝ}

theorem mono (h : Entry F r a b) (ha : a ≤ a') (hb : b ≤ b') : Entry F r a' b' where
  weak := h.weak.mono hb
  weight := h.weight.trans ha
  square := h.square.trans (add_le_add (ENNReal.ofReal_le_ofReal hb)
    (mul_le_mul' (ENNReal.ofReal_le_ofReal ha) le_rfl))

theorem add (h : Entry F r a b) (h' : Entry F r' a' b') :
    Entry F (fun y => r y + r' y) (a+a') (b+b') where
  weak := h.weak.add h'.weak
  weight := add_nonneg h.weight h'.weight
  square := by
    refine (eLpNorm_add_le h.weak.continuous.aestronglyMeasurable
      h'.weak.continuous.aestronglyMeasurable one_le_two).trans
        ((add_le_add h.square h'.square).trans_eq ?_)
    rw [ENNReal.ofReal_add h.weak.nonneg h'.weak.nonneg,ENNReal.ofReal_add h.weight h'.weight]
    ring

/-- Multiplication by a function with a square integrable gradient. -/
theorem coeff (h : Entry F r a b) {m : X → ℝ} {M : ℝ} (hm : Coefficient m M) :
    Entry F (fun y => m y * r y) (M*a) ((multiplierCost M + M)*b) where
  weak := (h.weak.coeff hm (.inr rfl)).mono
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hm.nonneg) h.weak.nonneg)
  weight := mul_nonneg hm.nonneg h.weight
  square := by
    have h₁ : eLpNorm (fun y => m y * r y) 2 volume ≤
        ENNReal.ofReal M * eLpNorm r 2 volume := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun y => ?_) 2
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hm.sup y) (norm_nonneg _)
    refine h₁.trans ((mul_le_mul' le_rfl h.square).trans ?_)
    rw [mul_add,← ENNReal.ofReal_mul hm.nonneg,← mul_assoc,← ENNReal.ofReal_mul hm.nonneg]
    exact add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (multiplierCost_nonneg hm.nonneg)) h.weak.nonneg)) le_rfl

theorem scale (h : Entry F r a b) (c : ℝ) : Entry F (fun y => c * r y) (|c| * a) (|c| * b) where
  weak := h.weak.scale c
  weight := mul_nonneg (abs_nonneg c) h.weight
  square := by
    have h₁ : eLpNorm (fun y => c * r y) 2 volume ≤ ENNReal.ofReal |c| * eLpNorm r 2 volume :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun y => (norm_mul c (r y)).le) 2
    refine h₁.trans ((mul_le_mul' le_rfl h.square).trans_eq ?_)
    rw [mul_add,← ENNReal.ofReal_mul (abs_nonneg c),← mul_assoc,
      ← ENNReal.ofReal_mul (abs_nonneg c)]

theorem neg (h : Entry F r a b) : Entry F (fun y => -r y) a b where
  weak := h.weak.neg
  weight := h.weight
  square := (eLpNorm_neg r 2 volume).trans_le h.square

theorem sub (h : Entry F r a b) (h' : Entry F r' a' b') :
    Entry F (fun y => r y - r' y) (a+a') (b+b') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum₂ {r : Fin 2 → X → ℝ} (h : ∀ i, Entry F (r i) a b) :
    Entry F (fun y => ∑ i, r i y) (2*a) (2*b) := by
  simpa only [Fin.sum_univ_two,two_mul] using (h 0).add (h 1)

/-- A square integrable function. -/
theorem of_sized (h : Sized 2 r b) : Entry F r 0 b where
  weak := .of_L2 h.continuous h.nonneg h.bound
  weight := le_rfl
  square := h.bound.trans le_self_add

/-- A function of order `-1/2` which is dominated by the comparison function. -/
theorem of_bulk (h : Weak (-(1/2)) r b) (hF : ∀ y, |r y| ≤ |F y|) : Entry F r 1 b where
  weak := h
  weight := zero_le_one
  square := by
    rw [ENNReal.ofReal_one,one_mul]
    exact (eLpNorm_mono hF).trans le_add_self

/-- A function dominated by a product and a square integrable function. -/
theorem product {α β c : X → ℝ} {A B E : ℝ} (hr : Continuous r) (hF : Continuous F)
    (hα : Sized 2 α A) (hβ : Sized 4 β B) (hc : Sized 2 c E)
    (h : ∀ y, |r y| ≤ |α y| * |β y| + |c y|) (ha : 0 ≤ a)
    (hd : ∀ y, |α y| * |β y| ≤ a * |F y|) : Entry F r a (fourCost*A*B + E) where
  weak := weak_product hr hα hβ hc h
  weight := ha
  square := by
    have h₁ : eLpNorm r 2 volume ≤ eLpNorm (fun y => a * |F y| + |c y|) 2 volume :=
      eLpNorm_mono_real fun y => (h y).trans (add_le_add (hd y) le_rfl)
    have h₂ : eLpNorm (fun y => a * |F y|) 2 volume ≤ ENNReal.ofReal a * eLpNorm F 2 volume :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun y => by
        rw [norm_mul,Real.norm_of_nonneg ha,Real.norm_eq_abs,abs_abs]
        rfl) 2
    have h₃ : 0 ≤ fourCost*A*B :=
      mul_nonneg (mul_nonneg fourCost_pos.le hα.nonneg) hβ.nonneg
    refine h₁.trans ((eLpNorm_add_le (continuous_const.mul hF.abs).aestronglyMeasurable
      hc.continuous.abs.aestronglyMeasurable one_le_two).trans ?_)
    rw [add_comm (ENNReal.ofReal _)]
    exact add_le_add h₂ (hc.abs.bound.trans (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_left h₃)))

end Entry

/-- The fibre vectors of the components of a pair `(iA,a)`. -/
def columns : Word 2 ⊕ Fin 2 → W₂ :=
  Sum.elim (fun w => Complex.I • fibreOf (WithLp.toLp 2 (Pi.single w 1),0))
    fun i => fibreOf (0,WithLp.toLp 2 (Pi.single i 1))

def columnCost : ℝ := ∑ k, ‖columns k‖

theorem columnCost_nonneg : 0 ≤ columnCost := Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The norm for the area is at most twice the norm for the coordinate measure. -/
theorem area_two {W : Type*} [NormedAddCommGroup W] {C₀ h η : ℝ} (P : Massive.Small C₀ h η)
    (f : X → W) : eLpNorm f 2 P.toPlane.area ≤ 2 * eLpNorm f 2 volume := by
  refine (eLpNorm_mono_measure f (area_double P)).trans ?_
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ⊤),smul_eq_mul]
  refine mul_le_mul' ?_ le_rfl
  refine (ENNReal.rpow_le_rpow_of_exponent_le one_le_two (z := 1) ?_).trans_eq
    (ENNReal.rpow_one 2)
  rw [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat]
  norm_num

/-- The norm of a source whose entries satisfy a common bound. -/
theorem entries_square {F : X → ℝ} {r : Word 2 ⊕ Fin 2 → X → ℝ} {a b : ℝ}
    (hr : ∀ k, Entry F (r k) a b) {l : X → W₂} (hl : ∀ y, l y = ∑ k, (r k y : ℂ) • columns k) :
    eLpNorm l 2 volume ≤ ENNReal.ofReal columnCost *
      (ENNReal.ofReal b + ENNReal.ofReal a * eLpNorm F 2 volume) := by
  have h₁ (k : Word 2 ⊕ Fin 2) : eLpNorm (fun y => (r k y : ℂ) • columns k) 2 volume ≤
      ENNReal.ofReal ‖columns k‖ *
        (ENNReal.ofReal b + ENNReal.ofReal a * eLpNorm F 2 volume) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := r k) (c := ‖columns k‖)
      (.of_forall fun y => ?_) 2).trans (mul_le_mul' le_rfl (hr k).square)
    rw [norm_smul,Complex.norm_real,mul_comm]
  have h₂ : l = ∑ k, fun y => (r k y : ℂ) • columns k := by
    funext y
    rw [hl,Finset.sum_apply]
  rw [h₂]
  refine (eLpNorm_sum_le (fun k _ => ((Complex.continuous_ofReal.comp
    (hr k).weak.continuous).smul continuous_const).aestronglyMeasurable) one_le_two).trans ?_
  refine (Finset.sum_le_sum fun k _ => h₁ k).trans_eq ?_
  rw [← Finset.sum_mul,columnCost,ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]

end AngularGradient

open AngularGradient (Entry columns columnCost columnCost_nonneg sixCost entries_square
  solution_norms area_two)

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ) (y : X)

/-- The components of a pair `(iU,V)` along a cut. -/
theorem rotatedPair_columns (U : (ℝ × Space) [×2]→L[ℝ] ℝ) (V : (ℝ × Space) [×1]→L[ℝ] ℝ) :
    C.rotatedPair U V y = ∑ k, ((Sum.elim (fun w : Word 2 => U fun i => C.E y (w i))
      (fun i : Fin 2 => V ![C.E y i]) k : ℝ) : ℂ) • columns k := by
  let u : Hodge.Components ℂ 2 := WithLp.toLp 2 fun w => (U fun i => C.E y (w i) : ℂ)
  let z : Covector := WithLp.toLp 2 fun i => (V ![C.E y i] : ℂ)
  have h₁ : C.pair U 0 y = fibreOf (u,0) := rfl
  have h₂ : C.pair 0 V y = fibreOf (0,z) := by
    change fibreOf (WithLp.toLp 2 fun w => (((0 : (ℝ × Space) [×2]→L[ℝ] ℝ)
      fun i => C.E y (w i) : ℝ) : ℂ),z) = _
    congr 2
  have h₃ : u = ∑ w, (U fun i => C.E y (w i) : ℂ) • WithLp.toLp 2 (Pi.single w 1) := by
    ext w'
    simp [u,Pi.single_apply]
  have h₄ : z = ∑ i, (V ![C.E y i] : ℂ) • WithLp.toLp 2 (Pi.single i 1) := by
    ext i'
    fin_cases i' <;> simp [z]
  have h₅ : (u,(0 : Covector)) = ∑ w, (U fun i => C.E y (w i) : ℂ) •
      ((WithLp.toLp 2 (Pi.single w 1),0) : Hodge.Components ℂ 2 × Covector) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      exact h₃
    · rw [Prod.snd_sum]
      exact (Finset.sum_eq_zero fun _ _ => smul_zero _).symm
  have h₆ : ((0 : Hodge.Components ℂ 2),z) = ∑ i, (V ![C.E y i] : ℂ) •
      ((0,WithLp.toLp 2 (Pi.single i 1)) : Hodge.Components ℂ 2 × Covector) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      exact (Finset.sum_eq_zero fun _ _ => smul_zero _).symm
    · rw [Prod.snd_sum]
      exact h₄
  rw [rotatedPair,h₁,h₂,h₅,h₆,map_sum,map_sum,Finset.smul_sum,Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · rw [map_smul,smul_comm]
    rfl
  · rw [map_smul]
    rfl

end Sheet

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)

/-- The constant of the two norms on a cut. -/
def _root_.Curvature.Optical.MassiveShear.sectionCost {K : ℝ} (T : Thresholds K) : ℝ :=
  graphCost T.C * (2 * columnCost)

theorem _root_.Curvature.Optical.MassiveShear.sectionCost_nonneg (T : Thresholds K) :
    0 ≤ sectionCost T :=
  mul_nonneg (zero_le_one.trans graphCost_one) (mul_nonneg zero_le_two columnCost_nonneg)

variable {D v θ t} in
/-- The two norms on a cut of a field in the domain whose source has entries with common
bounds. -/
theorem InDomain.norms {Y l : X → W₂} (hd : D.InDomain v θ t Y)
    (he : ∀ y, shifted (D.cut v θ t) Y y = l y) {F : X → ℝ} {r : Word 2 ⊕ Fin 2 → X → ℝ}
    {a b : ℝ} (hr : ∀ k, Entry F (r k) a b)
    (hl : ∀ y, l y = ∑ k, (r k y : ℂ) • columns k) :
    eLpNorm Y 2 (D.cut v θ t).area ≤ ENNReal.ofReal (sectionCost T) *
        (ENNReal.ofReal b + ENNReal.ofReal a * eLpNorm F 2 volume) ∧
      eLpNorm Y 6 (D.cut v θ t).area ^ 6 ≤
        ENNReal.ofReal (2 * sixCost^6 * sectionCost T^4 * b^4 * (2*columnCost)^2) *
          (ENNReal.ofReal b + ENNReal.ofReal a * eLpNorm F 2 volume) ^ 2 := by
  obtain ⟨M,hM⟩ := T.second (D.plane v θ t) D.small_c
  have hG : 0 ≤ graphCost T.C := zero_le_one.trans graphCost_one
  have hc := columnCost_nonneg
  let z : Massive.Area (D.cut v θ t) W₂ := hd.shifted_memLp.toLp _
  have hz : ⇑z =ᵐ[(D.cut v θ t).area] shifted (D.cut v θ t) Y := hd.shifted_memLp.coeFn_toLp
  have h₁ : M.pivotInverse M.plus z = hd.cls :=
    (D.inverse_unique v θ (hM.graph.inverse M.plus z).1).trans (hd.eq_inverse hz).symm
  have hz' : ⇑z =ᵐ[(D.cut v θ t).area] l := hz.trans (.of_forall he)
  obtain ⟨h₂,h₃⟩ := solution_norms hM.graph hd.smooth hd.cls_ae hz' h₁ he
    (fun k => (hr k).weak) hl
  have h₄ : eLpNorm l 2 (D.cut v θ t).area ≤ ENNReal.ofReal (2*columnCost) *
      (ENNReal.ofReal b + ENNReal.ofReal a * eLpNorm F 2 volume) := by
    refine (area_two (D.plane v θ t) l).trans
      ((mul_le_mul' le_rfl (entries_square hr hl)).trans_eq ?_)
    rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat,mul_assoc]
  have h₅ : ∑ k, ‖columns k‖ * b = columnCost * b := (Finset.sum_mul ..).symm
  refine ⟨h₂.trans ((mul_le_mul' le_rfl h₄).trans_eq ?_),
    h₃.trans ((mul_le_mul' le_rfl (pow_le_pow_left' h₄ 2)).trans_eq ?_)⟩
  · rw [← mul_assoc,← ENNReal.ofReal_mul hG,sectionCost]
  · rw [mul_pow (ENNReal.ofReal (2*columnCost)),h₅,
      ← ENNReal.ofReal_pow (mul_nonneg zero_le_two hc),← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
        (pow_nonneg AngularGradient.sixCost_pos.le 6)) (pow_nonneg hG 4)) (by positivity)),
      sectionCost]
    congr 2
    ring

end Prepared

end Curvature.Optical.MassiveShear
