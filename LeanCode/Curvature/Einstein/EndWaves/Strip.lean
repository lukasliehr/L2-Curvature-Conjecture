import Curvature.Einstein.EndWaves.Products
import Curvature.Einstein.EndWaves.Truncation
import Curvature.Einstein.CanonicalSlab

/-!
# A common time strip for the truncated waves

For `st:fe001-1:waves`, the interval depends only on the common time
and state bounds. The filled region already gives the signature and the
orientation on the full open strip. Control of the time increment uses
only the first jet. The annular vacuum assertion uses the strict domain
of dependence of the same solution.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.EndWaves

open Sobolev (axis)
open Iteration (Uniform openSlab isOpen_openSlab metricField size Domain)
open Reduction (State E)
open CanonicalSlab (strictRegion)
open CanonicalData (g₀ g₁)

def speed : ℝ := Filled.cW (by norm_num : (1:ℝ) ≤ 4)
theorem speed_pos : 0 < speed := Filled.cW_pos _

def jetBound (M : ℝ) : ℝ := max 1 (Weighted.euclideanConstant.toReal * M)

theorem one_le_jetBound (M : ℝ) : 1 ≤ jetBound M := le_max_left _ _

theorem choose_time {T : ℝ} (hT : 0 < T) (M : ℝ) :
    ∃ a : ℝ, 0 < a ∧ 2*a < T/2 ∧ jetBound M * a ≤ 1/100 ∧ speed * a < 1 := by
  let a := min (T/8) (min ((1/100) / jetBound M) ((1/2) / speed))
  have hJ := zero_lt_one.trans_le (one_le_jetBound M)
  have hc := speed_pos
  have ha : a ≤ T/8 := min_le_left _ _
  have hb : a ≤ (1/100) / jetBound M := (min_le_right _ _).trans (min_le_left _ _)
  have hd : a ≤ (1/2) / speed := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a,by unfold a; positivity,by linarith,?_,?_⟩
  · rw [mul_comm]; exact (le_div_iff₀ hJ).mp hb
  · rw [mul_comm]; exact ((le_div_iff₀ hc).mp hd).trans_lt (by norm_num)

variable {a T H M R s : ℝ} {C : ℕ → ℕ → ℝ} {G₀ v₀ : Domain → E}
    {G : Iteration.Field E} {U : Iteration.Field State} {p : ℕ}
    (h : Uniform 4 T H C G₀ v₀ G U)

include h in
theorem signature {z : X} (hz : z ∈ openSlab T) :
    let A := metricField G z
    Symmetric.negativeIndex A.val = 1 ∧ Symmetric.positiveIndex A.val = 3 ∧
    futureTimelike A (Pi.single 0 1) ∧ (spatial A.val).PosDef ∧
      ‖A.val‖ ≤ 8 ∧ ‖A.val⁻¹‖ ≤ 8 := by
  let K := Filled.region (by norm_num : (1:ℝ) ≤ 4)
  have hv : metricField G z ∈ K.carrier := h.values hz
  obtain ⟨hn,hp,_,hs⟩ := K.signature hv
  obtain ⟨_,h₁,h₂,_⟩ := Filled.K_subset (by norm_num : (1:ℝ) ≤ 4) (h.values hz)
  exact ⟨hn,hp,K.time_future hv,hs,by norm_num at h₁; exact h₁,by norm_num at h₂; exact h₂⟩

include h in
theorem jet_bound (hp : 2 ≤ p) (hT : 0 < T)
    (hb : ∀ t ∈ Icc (-(T/2)) (T/2), size p (U t) ≤ M)
    {t : ℝ} (ht : t ∈ Icc (-(T/2)) (T/2)) (y : Domain) :
    jetNorm (jet (metricField G) (point t y)) ≤ jetBound M := by
  have ht' : t ∈ Ioo (-T) T := by constructor <;> linarith [ht.1,ht.2]
  rw [h.state _ (Iteration.point_mem_openSlab ht' y),Reduction.norm_toJet,
    Iteration.inSpacetime_point]
  have hc := h.smooth (T/2) ⟨by linarith,by linarith⟩
  have hh := factor_sup (hc.smooth ht) (hc.memSobolev p ht) (hb t ht)
    (α := 0) (by simpa [Weighted.degree] using hp) y
  rw [Mixed.derivs_zero] at hh
  exact hh.trans (le_max_right _ _)

private theorem time_derivative {g : X → Sym 4} {y : Domain} {t : ℝ}
    (hd : DifferentiableAt ℝ g (point t y)) :
    HasDerivAt (fun s => g (point s y)) (jet g (point t y) 0) t := by
  have ht : HasDerivAt (fun s => point s y) (axis 0) t := by
    rw [← spacetime_time]
    exact spacetime.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  exact hd.hasFDerivAt.comp_hasDerivAt t ht

private theorem time_le (V : FirstJet) : ‖V 0‖ ≤ jetNorm V := by
  refine (op_le_entryNorm _).trans ?_
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change entryNorm (V 0) ^ 2 ≤ jetNorm V ^ 2
  rw [jetNorm_sq]
  exact Finset.single_le_sum (f := fun i => entryNorm (V i)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ _)

include h in
theorem increment (hp : 2 ≤ p) (ha : 0 < a) (hat : 2*a < T/2)
    (hb : ∀ t ∈ Icc (-(T/2)) (T/2), size p (U t) ≤ M)
    (hsmall : jetBound M * a ≤ 1/100) {t : ℝ} (ht : |t| ≤ a) (y : Domain) :
    ‖(metricField G (point t y)).val - (metricField G (point 0 y)).val‖ ≤ 1/100 := by
  let f (z : ℝ) := metricField G (point z y)
  let d (z : ℝ) := jet (metricField G) (point z y) 0
  have hT : 0 < T := by linarith
  have hd (z) (hz : z ∈ Icc (-a) a) : HasDerivWithinAt f (d z) (Icc (-a) a) z := by
    have hm : point z y ∈ openSlab T :=
      Iteration.point_mem_openSlab (by constructor <;> linarith [hz.1,hz.2]) y
    exact (time_derivative ((h.solves.smooth.contDiffAt
      ((isOpen_openSlab T).mem_nhds hm)).differentiableAt (by simp))).hasDerivWithinAt
  have hl (z) (hz : z ∈ Icc (-a) a) : ‖d z‖ ≤ jetBound M :=
    (time_le _).trans (jet_bound h hp hT hb (by constructor <;> linarith [hz.1,hz.2] :
      z ∈ Icc (-(T/2)) (T/2)) y)
  have hx : (0:ℝ) ∈ Icc (-a) a := ⟨by linarith,ha.le⟩
  have he := (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le hd hl hx
    (abs_le.mp ht)
  rw [sub_zero, Real.norm_eq_abs] at he
  exact he.trans ((mul_le_mul_of_nonneg_left ht (zero_le_one.trans (one_le_jetBound M))).trans hsmall)

theorem interior_annulus {y : Domain} (hy : y ∈ annulus (s+1) (R-1)) :
    ENNReal.ofReal 1 ≤ infEDist y (annulus s R)ᶜ := by
  refine le_infEDist.mpr fun x hx => ?_
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  by_contra! h
  rw [dist_eq_norm] at h
  have hh := abs_le.mp (abs_norm_sub_norm_le y x)
  exact hx (show x ∈ annulus s R from ⟨by linarith [hy.1,hh.2],by linarith [hy.2,hh.1]⟩)

theorem vacuum {g : X → Sym 4} (ha : 0 < a) (hat : 2*a < T/2) (hc : speed*a < 1)
    (hv : ∀ z ∈ strictRegion T speed (annulus s R), Chart.ricci (metric g) z = 0)
    {t : ℝ} {y : Domain} (ht : |t| < a) (hy : y ∈ annulus (s+1) (R-1)) :
    Chart.ricci (metric g) (point t y) = 0 := by
  apply hv
  rw [CanonicalSlab.strictRegion_point]
  refine ⟨by linarith,lt_of_lt_of_le ?_ (interior_annulus hy)⟩
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    ((mul_lt_mul_of_pos_left ht speed_pos).trans hc)

theorem canonical_agreement {g : X → Sym 4} {A B A' B' : CanonicalData.Field}
    (hT : 0 < T) (hd : HasData (openSlab T) g (g₀ A) (g₁ A B))
    (hA : EqOn A A' (annulus s R)) (hB : EqOn B B' (annulus s R))
    {y : Domain} (hy : y ∈ annulus s R) :
    g (point 0 y) = g₀ A' y ∧ jet g (point 0 y) 0 = g₁ A' B' y := by
  have hm := Iteration.point_mem_openSlab (show (0:ℝ) ∈ Ioo (-T) T from ⟨by linarith,hT⟩) y
  have he := hd y hm
  rw [jetWithin_eq (by rwa [(isOpen_openSlab T).interior_eq] : point 0 y ∈ interior (openSlab T))] at he
  have hh (i j k : Fin 3) : CanonicalData.dh A y i j k = CanonicalData.dh A' y i j k := by
    have h₁ : (fun x => A x j k) =ᶠ[𝓝 y] fun x => A' x j k :=
      (hA.eventuallyEq_of_mem ((annulus_open _ _).mem_nhds hy)).mono fun _ hx =>
        congrArg (fun m : Mat 3 => m j k) hx
    exact DFunLike.congr_fun h₁.fderiv_eq _
  have hsh : CanonicalData.shift A y = CanonicalData.shift A' y := by
    funext i
    simp only [CanonicalData.shift,hA hy,hh]
  simpa only [g₀,g₁,CanonicalData.trace,hsh,hA hy,hB hy] using he

end Curvature.Einstein.EndWaves
