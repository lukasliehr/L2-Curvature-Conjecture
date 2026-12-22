import Curvature.Einstein.CanonicalSlab
import Curvature.WaveAtlas.Cut.Geometry

/-!
# Localizing a vacuum pair on a ball

For `st:a16-harmonic-overlap:model`, the representatives can take
arbitrary values outside the outer ball. Equality on the inner open
ball identifies every derivative in the constraints and canonical data.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Einstein.FixedCylinder

open CanonicalData (g₀ g₁)
open ConstraintFields
open EndWaves.Constraints (gamma_local ricci_local)
open Iteration (Domain)
open RicciCoordinates (part)
open Weighted.TensorChange (Comparable)

variable {U : Set Domain} {h k h' k' : ConstraintFields.Field}

private theorem entry_derivative (ho : IsOpen U) (hh : EqOn h' h U)
    {x : Domain} (hx : x ∈ U) (i j : Fin 3) :
    fderiv ℝ (fun y => h' y i j) x = fderiv ℝ (fun y => h y i j) x := by
  have he : (fun y => h' y i j) =ᶠ[𝓝 x] fun y => h y i j :=
    (hh.eventuallyEq_of_mem (ho.mem_nhds hx)).mono fun _ hy =>
      congrArg (fun A : Mat 3 => A i j) hy
  exact he.fderiv_eq

theorem vacuum_local (ho : IsOpen U) (hh : EqOn h' h U) (hk : EqOn k' k U)
    (hv : Vacuum U h k) : Vacuum U h' k' := by
  intro x hx
  constructor
  · simpa only [hamiltonian,scalar,trace,normSq,ricci_local ho hh hx,hh hx,hk hx]
      using (hv x hx).1
  · intro j
    have ht : EqOn (trace h' k') (trace h k) U := by
      intro y hy
      rw [trace,trace,hh hy,hk hy]
    have hd := (ht.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
    have hΓ (a i l) := gamma_local ho hh a i l hx
    simpa only [momentum,divergence,covariant,part,hd,hΓ,entry_derivative ho hk hx,
      hh hx,hk hx] using (hv x hx).2 j

theorem canonical_local (ho : IsOpen U) (hh : EqOn h' h U) (hk : EqOn k' k U) :
    EqOn (g₀ h') (g₀ h) U ∧ EqOn (g₁ h' k') (g₁ h k) U := by
  constructor
  · intro x hx
    rw [g₀,g₀,hh hx]
  · intro x hx
    have hs : CanonicalData.shift h' x = CanonicalData.shift h x := by
      funext i
      simp only [CanonicalData.shift,CanonicalData.dh,entry_derivative ho hh hx,hh hx]
    simp only [g₁,CanonicalData.trace,hs,hh hx,hk hx]

/-- The spatial patch, ellipticity and decay hold on all of space.
The constraints and canonical jets are retained on the inner ball. -/
theorem localize {Λ : ℝ} {χ : Domain → ℝ} (hΛ : 1 ≤ Λ) (hs : ContDiff ℝ ∞ χ)
    (ht : tsupport χ ⊆ ball 0 2) (hr : ∀ x, χ x ∈ Icc (0:ℝ) 1)
    (he : ∀ x ∈ ball (0:Domain) (7/4), χ x = 1)
    (hp : Patch (ball 0 2) h k) (hb : ∀ x ∈ ball 0 2, Comparable (h x) Λ⁻¹ Λ)
    (hv : Vacuum (ball 0 2) h k) :
    let h' := fun x => 1 + χ x • (h x - 1)
    let k' := fun x => χ x • k x
    Patch univ h' k' ∧ (∀ x, Comparable (h' x) Λ⁻¹ Λ) ∧ CanonicalSlab.Decay h' ∧
      Vacuum (ball 0 (7/4)) h' k' ∧ EqOn (g₀ h') (g₀ h) (ball 0 (7/4)) ∧
      EqOn (g₁ h' k') (g₁ h k) (ball 0 (7/4)) := by
  intro h' k'
  let V : Weighted.Region := ⟨ball 0 2,isOpen_ball⟩
  have hm : ContDiff ℝ ∞ (χ • (h - 1)) :=
    WaveAtlas.CutoffEstimates.smooth (V := V) hs ht (hp.smooth_metric.sub contDiffOn_const)
  have hm' : ContDiff ℝ ∞ h' := contDiff_const.add hm
  have hk' : ContDiff ℝ ∞ k' := WaveAtlas.CutoffEstimates.smooth (V := V) hs ht hp.smooth_second
  have H (x : Domain) :
      (h' x).PosDef ∧ Comparable (h' x) Λ⁻¹ Λ ∧ (k' x).IsSymm := by
    by_cases hx : x ∈ ball (0:Domain) 2
    · have hq := WaveAtlas.Cut.convex_metric (hr x) hΛ (hp.positive x hx) (hb x hx)
      exact ⟨hq.1,hq.2,(hp.symmetric x hx).smul _⟩
    have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (ht h))
    simp only [h',k',hz,zero_smul,add_zero]
    refine ⟨Matrix.PosDef.one,fun v => ?_,Matrix.isSymm_zero⟩
    rw [Matrix.one_mulVec,← Symmetric.inner_eq_dot v v,real_inner_self_eq_norm_sq]
    exact ⟨mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ hΛ),
      le_mul_of_one_le_left (sq_nonneg _) hΛ⟩
  have hh : EqOn h' h (ball 0 (7/4)) := by
    intro x hx
    dsimp only [h']
    rw [he x hx,one_smul,add_comm,sub_add_cancel]
  have hk : EqOn k' k (ball 0 (7/4)) := by
    intro x hx
    dsimp only [k']
    rw [he x hx,one_smul]
  refine ⟨⟨isOpen_univ,RicciCoordinates.coord_regular hm'.contDiffOn,
    RicciCoordinates.coord_regular hk'.contDiffOn,fun x _ => (H x).1,fun x _ => (H x).2.2⟩,
    fun x => (H x).2.1,?_,vacuum_local isOpen_ball hh hk ?_,canonical_local isOpen_ball hh hk⟩
  · have hc : HasCompactSupport χ :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport χ)
        (ht.trans ball_subset_closedBall)
    have hd : h' - (fun _ => 1) = χ • (h - 1) :=
      funext fun x => add_sub_cancel_left 1 (χ x • (h x - 1))
    rw [CanonicalSlab.Decay,hd]
    exact hm.continuous.memLp_of_hasCompactSupport hc.smul_right
  · exact fun x hx => hv x (ball_subset_ball (by norm_num) hx)

end Curvature.Einstein.FixedCylinder
