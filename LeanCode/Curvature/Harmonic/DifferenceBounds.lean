import Curvature.Harmonic.Difference

/-!
# Estimates uniform in the difference step

Lemma 17.32 (`sc:harmonic:ricci-flat-smooth`). The factor in a controlled
estimate is kept when multiplying by a uniformly bounded family. In the
first step it can include the square root of the unknown Hessian size.
-/

open Filter MeasureTheory Finset
open scoped ENNReal Topology
noncomputable section

namespace Curvature.RicciCoordinates.Difference

/-- Translates and differences of one scalar derivative of order l.
Only values at shifts between zero and m steps are involved. -/
def Translated (S : Set (X 3)) (e : Fin 3) (m l : ℕ) (f : Scalar) : Prop :=
  ∀ j k : ℕ, j+k ≤ m →
    (j+l ≤ m+1 → Uniform (volume.restrict S) 2
      (fun h x => delta e h j f (x + k • (h • axis e)))) ∧
    (j+l ≤ m → Uniform (volume.restrict S) 4
      (fun h x => delta e h j f (x + k • (h • axis e)))) ∧
    (j+l ≤ m-1 → Uniform (volume.restrict S) ⊤
      (fun h x => delta e h j f (x + k • (h • axis e))))

variable {μ ν : Measure (X 3)} {p q r : ℝ≥0∞} {b c : ℝ → ℝ} {u v : ℝ → Scalar}

theorem Controlled.congr (hu : Controlled μ p b u)
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), u h =ᵐ[μ] v h) : Controlled μ p b v := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C,hC,?_⟩
  filter_upwards [h,he] with t ht heq
  exact ⟨ht.1.ae_eq heq, by rw [← eLpNorm_congr_ae heq]; exact ht.2⟩

theorem Controlled.mono (hu : Controlled μ p b u)
    (hb : ∀ᶠ h in 𝓝[>] (0:ℝ), b h ≤ c h) : Controlled μ p c u := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hb] with t ht hle
  exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_left hle hC)⟩

theorem Controlled.mono_measure (hu : Controlled μ p b u) (hm : ν ≤ μ) :
    Controlled ν p b u := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with t ht
  exact ⟨ht.1.mono_measure hm, (ENNReal.toReal_mono ht.1.2.ne
    (eLpNorm_mono_measure _ hm)).trans ht.2⟩

theorem Controlled.add (hu : Controlled μ p b u) (hv : Controlled μ p b v) (hp : 1 ≤ p) :
    Controlled μ p b (fun h x => u h x + v h x) := by
  obtain ⟨C,hC,h⟩ := hu
  obtain ⟨D,hD,h'⟩ := hv
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [h,h'] with t ht ht'
  refine ⟨ht.1.add ht'.1,?_⟩
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht.1.2.ne, ht'.1.2.ne⟩)
    (eLpNorm_add_le ht.1.1 ht'.1.1 hp)
  rw [ENNReal.toReal_add ht.1.2.ne ht'.1.2.ne] at he
  rw [add_mul]
  exact he.trans (add_le_add ht.2 ht'.2)

theorem Controlled.sub (hu : Controlled μ p b u) (hv : Controlled μ p b v) (hp : 1 ≤ p) :
    Controlled μ p b (fun h x => u h x - v h x) := by
  obtain ⟨C,hC,h⟩ := hu
  obtain ⟨D,hD,h'⟩ := hv
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [h,h'] with t ht ht'
  refine ⟨ht.1.sub ht'.1,?_⟩
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht.1.2.ne, ht'.1.2.ne⟩)
    (eLpNorm_sub_le ht.1.1 ht'.1.1 hp)
  rw [ENNReal.toReal_add ht.1.2.ne ht'.1.2.ne] at he
  rw [add_mul]
  exact he.trans (add_le_add ht.2 ht'.2)

theorem Controlled.const_mul (hu : Controlled μ p b u) (d : ℝ) :
    Controlled μ p b (fun h x => d * u h x) := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨‖d‖ * C,mul_nonneg (norm_nonneg _) hC,?_⟩
  filter_upwards [h] with t ht
  refine ⟨ht.1.const_mul d,?_⟩
  change (eLpNorm (d • u t) p μ).toReal ≤ _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, mul_assoc]
  exact mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)

theorem Controlled.sum {ι : Type*} [Fintype ι] {u : ι → ℝ → Scalar}
    (hu : ∀ i, Controlled μ p b (u i)) (hp : 1 ≤ p) :
    Controlled μ p b (fun h x => ∑ i, u i h x) := by
  unfold Controlled at hu
  choose C hC h using hu
  refine ⟨∑ i, C i, sum_nonneg fun i _ => hC i,?_⟩
  filter_upwards [eventually_all.mpr h] with t ht
  have hm (i : ι) := (ht i).1
  refine ⟨memLp_finsetSum _ (fun i _ => hm i),?_⟩
  have hfin := fun i (_ : i ∈ (univ : Finset ι)) => (hm i).2.ne
  have he := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin)
    (eLpNorm_sum_le (f := fun i => u i t) (fun i _ => (hm i).1) hp)
  rw [ENNReal.toReal_sum hfin] at he
  rw [sum_mul]
  simpa only [← Finset.sum_apply] using he.trans (sum_le_sum fun i _ => (ht i).2)

theorem Controlled.mul (hu : Controlled μ p b u) (hv : Uniform μ q v)
    [ENNReal.HolderTriple p q r] : Controlled μ r b (fun h x => u h x * v h x) := by
  obtain ⟨C,hC,h⟩ := hu
  obtain ⟨D,hD,h'⟩ := hv
  refine ⟨C*D,mul_nonneg hC hD,?_⟩
  filter_upwards [h,h'] with t ht ht'
  refine ⟨ht'.1.mul' ht.1,?_⟩
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ht.1.2.ne ht'.1.2.ne)
    (eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r) ht'.1.1 ht.1.1)
  rw [ENNReal.toReal_mul] at he
  have hD' := ht'.2
  rw [mul_one] at hD'
  exact he.trans ((mul_le_mul ht.2 hD' ENNReal.toReal_nonneg
    (ENNReal.toReal_nonneg.trans ht.2)).trans_eq (mul_right_comm _ _ _))

theorem Controlled.mul_left (hu : Controlled μ p b u) (hv : Uniform μ q v)
    [hp : ENNReal.HolderTriple q p r] : Controlled μ r b (fun h x => v h x * u h x) := by
  haveI : ENNReal.HolderTriple p q r := ⟨by rw [add_comm]; exact hp.inv_add_inv_eq_inv⟩
  exact (hu.mul hv).congr (.of_forall fun _ => .of_forall fun _ => mul_comm _ _)

theorem uniform_const {f : Scalar} (hf : MemLp f p μ) :
    Uniform μ p (fun _ => f) :=
  ⟨_, ENNReal.toReal_nonneg, .of_forall fun _ => ⟨hf, (mul_one _).symm.le⟩⟩

theorem Controlled.translate (hu : Controlled volume p b u) (z : ℝ → X 3) :
    Controlled volume p b (fun h x => u h (x + z h)) := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with t ht
  have hm := measurePreserving_add_right volume (z t)
  exact ⟨ht.1.comp_measurePreserving hm,
    (congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving ht.1.1 hm)).trans_le ht.2⟩

end Curvature.RicciCoordinates.Difference
