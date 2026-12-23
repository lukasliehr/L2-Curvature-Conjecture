import Curvature.Optical.InitialCap.Expansion.Operators

/-!
# Families with square integral bounds

For step 1 of Lemma `st:fd096-3:expansion`. Bounded continuous families act on families with
linear square integral bounds. This gives the first bound for the derivative of the angular
derivative of the normal and the bounds for the torsion defect.
-/

open Filter MeasureTheory Metric Set Matrix Module
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Sharp (X)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {η : ι → ℝ} {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Continuous and uniformly bounded. -/
structure Bdd (a : ι → X → E) : Prop where
  cont : ∀ i, Continuous (a i)
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ i y, ‖a i y‖ ≤ K

/-- Continuous with a square integral linear in the size. -/
structure Two (η : ι → ℝ) (f : ι → X → E) : Prop where
  cont : ∀ i, Continuous (f i)
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ i, eLpNorm (f i) 2 volume ≤ ENNReal.ofReal (K * η i)

theorem Coef.bdd {a : ι → X → E} (h : Coef a) : Bdd a := by
  obtain ⟨K,hK,hb⟩ := h.bound
  exact ⟨fun i => (h.smooth i).continuous,K,hK,fun i => (hb i).1⟩

theorem Half.two [FiniteDimensional ℝ E] {f : ι → X → E} (h : Half η f) (hη : ∀ i, 0 ≤ η i) :
    Two η f := by
  obtain ⟨K,hK,hb⟩ := h.lp hη
  exact ⟨fun i => (h.smooth i).continuous,K,hK,fun i => (hb i).1⟩

namespace Bdd
variable {a : ι → X → E} {b : ι → X → F}

theorem bilin (B : E →L[ℝ] F →L[ℝ] G) (h : Bdd a) (k : Bdd b) :
    Bdd (fun i y => B (a i y) (b i y)) := by
  obtain ⟨K,hK,ha⟩ := h.bound
  obtain ⟨M,hM,hb⟩ := k.bound
  refine ⟨fun i => (B.continuous.comp (h.cont i)).clm_apply (k.cont i),‖B‖*K*M,by positivity,
    fun i y => (B.le_opNorm₂ _ _).trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i y) (norm_nonneg B)) (hb i y) (norm_nonneg _)
    (by positivity)

theorem apply {T : ι → X → E →L[ℝ] F} (hT : Bdd T) (ha : Bdd a) : Bdd (fun i y => T i y (a i y)) :=
  bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hT ha

theorem comp_op {T : ι → X → F →L[ℝ] G} {S : ι → X → E →L[ℝ] F} (hT : Bdd T) (hS : Bdd S) :
    Bdd (fun i y => (T i y).comp (S i y)) := bilin (ContinuousLinearMap.compL ℝ E F G) hT hS

end Bdd

namespace Two
variable {f f' : ι → X → E} {a : ι → X → F}

omit [NormedSpace ℝ E] in
theorem congr (h : Two η f) (he : ∀ i y, f' i y = f i y) : Two η f' := by
  rwa [show f' = f from funext fun i => funext fun y => he i y]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem of_le {K : ℝ} (hK : 0 ≤ K) (h : Two η f) {g : ι → X → F} (hg : ∀ i y, ‖g i y‖ ≤ K * ‖f i y‖)
    (hc : ∀ i, Continuous (g i)) : Two η g := by
  obtain ⟨M,hM,hb⟩ := h.bound
  refine ⟨hc,K*M,mul_nonneg hK hM,fun i => (eLpNorm_mono_real (hg i)).trans ?_⟩
  exact (scaled hK (hb i)).trans_eq (by rw [mul_assoc])

omit [NormedSpace ℝ E] in
theorem neg (h : Two η f) : Two η (fun i y => -f i y) := by
  obtain ⟨K,hK,hb⟩ := h.bound
  exact ⟨fun i => (h.cont i).neg,K,hK,fun i => (eLpNorm_neg (f i) 2 volume).trans_le (hb i)⟩

omit [NormedSpace ℝ E] in
theorem add (hη : ∀ i, 0 ≤ η i) (h : Two η f) (k : Two η f') :
    Two η (fun i y => f i y + f' i y) := by
  obtain ⟨K,hK,hb⟩ := h.bound
  obtain ⟨M,hM,hc⟩ := k.bound
  refine ⟨fun i => (h.cont i).add (k.cont i),K+M,add_nonneg hK hM,fun i => ?_⟩
  refine (eLpNorm_add_le (h.cont i).aestronglyMeasurable (k.cont i).aestronglyMeasurable
    (by norm_num)).trans ((add_le_add (hb i) (hc i)).trans_eq ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg hK (hη i)) (mul_nonneg hM (hη i)),add_mul]

omit [NormedSpace ℝ E] in
theorem sub (hη : ∀ i, 0 ≤ η i) (h : Two η f) (k : Two η f') :
    Two η (fun i y => f i y - f' i y) :=
  (h.add hη k.neg).congr fun _ _ => sub_eq_add_neg _ _

theorem bilin (B : F →L[ℝ] E →L[ℝ] G) (ha : Bdd a) (h : Two η f) :
    Two η (fun i y => B (a i y) (f i y)) := by
  obtain ⟨K,hK,hb⟩ := ha.bound
  refine Two.of_le (K := ‖B‖*K) (by positivity) h (fun i y => ?_)
    fun i => (B.continuous.comp (ha.cont i)).clm_apply (h.cont i)
  exact (B.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hb i y) (norm_nonneg B)) (norm_nonneg _))

theorem bilin' (B : E →L[ℝ] F →L[ℝ] G) (h : Two η f) (ha : Bdd a) :
    Two η (fun i y => B (f i y) (a i y)) := bilin (flipL B) ha h

theorem clm (h : Two η f) (L : E →L[ℝ] G) : Two η (fun i y => L (f i y)) :=
  Two.of_le (norm_nonneg L) h (fun _ _ => L.le_opNorm _) fun i => L.continuous.comp (h.cont i)

theorem apply {T : ι → X → E →L[ℝ] F} (hT : Bdd T) (h : Two η f) :
    Two η (fun i y => T i y (f i y)) := bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) hT h

theorem apply' {T : ι → X → F →L[ℝ] E} (hT : Two η T) (ha : Bdd a) :
    Two η (fun i y => T i y (a i y)) := bilin' (ContinuousLinearMap.id ℝ (F →L[ℝ] E)) hT ha

theorem comp_op {T : ι → X → F →L[ℝ] G} {S : ι → X → E →L[ℝ] F} (hT : Bdd T) (hS : Two η S) :
    Two η (fun i y => (T i y).comp (S i y)) := bilin (ContinuousLinearMap.compL ℝ E F G) hT hS

theorem comp_op' {T : ι → X → F →L[ℝ] G} {S : ι → X → E →L[ℝ] F} (hT : Two η T) (hS : Bdd S) :
    Two η (fun i y => (T i y).comp (S i y)) := bilin' (ContinuousLinearMap.compL ℝ E F G) hT hS

theorem rank {α : ι → X → E →L[ℝ] ℝ} {z : ι → X → F} (h : Two η α) (hz : Bdd z) :
    Two η (fun i y => (α i y).smulRight (z i y)) :=
  bilin' (ContinuousLinearMap.smulRightL ℝ E F) h hz

theorem rank' {α : ι → X → E →L[ℝ] ℝ} {z : ι → X → F} (h : Bdd α) (hz : Two η z) :
    Two η (fun i y => (α i y).smulRight (z i y)) :=
  bilin (ContinuousLinearMap.smulRightL ℝ E F) h hz

theorem mul {s t : ι → X → ℝ} (hs : Bdd s) (ht : Two η t) : Two η (fun i y => s i y * t i y) :=
  bilin (ContinuousLinearMap.mul ℝ ℝ) hs ht

end Two

/-- A bounded smooth family with a square integrable derivative is a coefficient. -/
theorem Coef.of_two {a : ι → X → E} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hb : ∃ B : ℝ, ∀ i y, ‖a i y‖ ≤ B) (hT : ∃ T : ℝ, ∀ i, η i ≤ T)
    (h : Two η (fun i y => fderiv ℝ (a i) y)) : Coef a := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨T,hT⟩ := hT
  obtain ⟨K,hK,hL⟩ := h.bound
  refine ⟨ha,max (max B 0) (K*T),(le_max_right _ _).trans (le_max_left _ _),fun i =>
    ⟨fun y => ((hB i y).trans (le_max_left _ _)).trans (le_max_left _ _),?_⟩⟩
  exact (hL i).trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left (hT i) hK).trans (le_max_right _ _)))

/-- The form `(a,b) ↦ B (S a) (T b)`. -/
def mix (B : Chart.Form F) (S T : E →L[ℝ] F) : Chart.Form E :=
  ((ContinuousLinearMap.compL ℝ E F ℝ).flip T).comp (B.comp S)

theorem mix_apply (B : Chart.Form F) (S T : E →L[ℝ] F) (a b : E) :
    mix B S T a b = B (S a) (T b) := rfl

theorem Half.mix_first [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {B : ι → X → Chart.Form F}
    {S T : ι → X → E →L[ℝ] F} (hB : Coef B) (hS : Half η S) (hT : Coef T) :
    Half η (fun i y => mix (B i y) (S i y) (T i y)) :=
  (Half.comp_op (hT.clm (ContinuousLinearMap.compL ℝ E F ℝ).flip) (Half.comp_op hB hS)).congr
    fun _ _ => rfl

end Curvature.Optical.InitialCap
