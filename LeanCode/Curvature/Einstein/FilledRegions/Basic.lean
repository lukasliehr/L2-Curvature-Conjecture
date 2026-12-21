import Curvature.Einstein.CanonicalData
import Curvature.Einstein.CompactSeparation

/-!
# Regions around canonical filled data

Definition 27.47 and Lemma 27.48 (`st:fm029-7:region` and
`st:fm029-7:region-properties`). The canonical diagonal matrices form
a compact set inside the strict region for twice the parameter. All
distances and thickenings use the Euclidean operator norm.
-/

open Filter Matrix Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Filled
open CanonicalData (diag)

def spatialSet (Λ : ℝ) : Set (Sym 3) :=
  {a | ∀ v : SpatialVector, Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ a.val *ᵥ v.ofLp ∧
    v.ofLp ⬝ᵥ a.val *ᵥ v.ofLp ≤ Λ * ‖v‖^2}

def C (Λ : ℝ) : Set (Sym 4) := diag '' spatialSet Λ

def S (Λ : ℝ) : Set (Sym 4) := strictCanonical (2*Λ)

def delta (Λ : ℝ) : ℝ := separation (C Λ) (S Λ)ᶜ

def K (Λ : ℝ) : Set (Sym 4) := {z | infDist z (C Λ) ≤ delta Λ / 2}

variable {Λ : ℝ} {a : Sym 3} {z : Sym 4}

/-- The strict spatial bound is positive definiteness of the difference. -/
theorem mem_S :
    z ∈ S Λ ↔ IsUnit z.val ∧ ‖z.val‖ < 2*Λ ∧ ‖z.val⁻¹‖ < 2*Λ ∧
      z.val⁻¹ 0 0 < -(2*Λ)⁻¹ ∧ (spatial z.val⁻¹ - (2*Λ)⁻¹ • (1 : Mat 3)).PosDef := by
  rw [S,mem_strictCanonical]
  have he (v : SpatialVector) : v.ofLp ⬝ᵥ (spatial z.val⁻¹ - (2*Λ)⁻¹ • (1 : Mat 3)) *ᵥ v.ofLp =
      v.ofLp ⬝ᵥ spatial z.val⁻¹ *ᵥ v.ofLp - (2*Λ)⁻¹ * ‖v‖^2 := by
    rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec,one_mulVec,dotProduct_smul,
      smul_eq_mul,← Symmetric.inner_eq_dot v v,real_inner_self_eq_norm_sq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  constructor
  · intro h
    apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr
      (((symm z).inv.submatrix Fin.succ).sub (Matrix.isSymm_one.smul _)))
    intro w hw
    let v : SpatialVector := WithLp.toLp 2 w
    have hv : v ≠ 0 := fun e => hw (congrArg WithLp.ofLp e)
    rw [star_trivial]
    exact (sub_pos.mpr (h v hv)).trans_eq (he v).symm
  · intro h v hv
    have hh := h.dotProduct_mulVec_pos (show v.ofLp ≠ 0 from
      fun e => hv (WithLp.ofLp_injective 2 e))
    rw [star_trivial,he] at hh
    exact sub_pos.mp hh

theorem S_open (Λ : ℝ) : IsOpen (S Λ) := strictCanonical_open _

theorem S_subset (Λ : ℝ) : S Λ ⊆ canonicalSet (2*Λ) := strictCanonical_subset _

theorem zero_notMem_S (Λ : ℝ) : (0 : Sym 4) ∉ S Λ := by
  intro h
  exact not_isUnit_zero (show IsUnit (0 : Mat 4) from h.1)

theorem exterior_nonempty (Λ : ℝ) : (S Λ)ᶜ.Nonempty := ⟨0,zero_notMem_S Λ⟩

theorem spatialSet_closed (Λ : ℝ) : IsClosed (spatialSet Λ) := by
  rw [spatialSet,setOf_forall]
  refine isClosed_iInter fun v => ?_
  have hc : Continuous (fun a : Sym 3 => v.ofLp ⬝ᵥ a.val *ᵥ v.ofLp) :=
    continuous_const.dotProduct (continuous_subtype_val.matrix_mulVec continuous_const)
  exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

theorem spatialSet_compact (hΛ : 1 ≤ Λ) : IsCompact (spatialSet Λ) := by
  apply (isCompact_closedBall (0 : Sym 3) Λ).of_isClosed_subset (spatialSet_closed Λ)
  intro a ha
  have hn := (CanonicalData.diag_mem (a := a) hΛ ha).2.1
  rw [CanonicalData.diag_val,CanonicalData.diagonal_norm] at hn
  rw [mem_closedBall,dist_zero_right]
  exact (le_max_right _ _).trans hn

theorem diag_continuous : Continuous CanonicalData.diag := by
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  apply continuous_matrix
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · rename_i i j
    exact continuous_subtype_val.matrix_elem i j

theorem g₀_mem_C {U : Set SpatialVector} {h k : CanonicalData.Field}
    (p : CanonicalData.Patch U h k) {x : SpatialVector} (hx : x ∈ U)
    (hh : ∀ v : SpatialVector, Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ h x *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ h x *ᵥ v.ofLp ≤ Λ * ‖v‖^2) : CanonicalData.g₀ h x ∈ C Λ := by
  refine ⟨CanonicalData.symmetrize (h x),?_,rfl⟩
  rw [spatialSet,mem_setOf,CanonicalData.symmetrize_eq (p.metric_symm hx)]
  exact hh

theorem C_compact (hΛ : 1 ≤ Λ) : IsCompact (C Λ) :=
  (spatialSet_compact hΛ).image diag_continuous

theorem eta_mem_C (hΛ : 1 ≤ Λ) : eta ∈ C Λ := by
  let e : Sym 3 := symmetric 1 Matrix.isSymm_one
  refine ⟨e,?_,?_⟩
  · intro v
    change Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ (1 : Mat 3) *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ (1 : Mat 3) *ᵥ v.ofLp ≤ Λ * ‖v‖^2
    rw [one_mulVec,← Symmetric.inner_eq_dot,real_inner_self_eq_norm_sq]
    exact ⟨mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ hΛ),
      le_mul_of_one_le_left (sq_nonneg _) hΛ⟩
  apply Subtype.ext
  rw [CanonicalData.diag_val]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [e,symmetric,eta,diagonal_apply,Matrix.one_apply]
  exact (Fin.succ_ne_zero _).symm

theorem C_nonempty (hΛ : 1 ≤ Λ) : (C Λ).Nonempty := ⟨eta,eta_mem_C hΛ⟩

theorem C_subset (hΛ : 1 ≤ Λ) : C Λ ⊆ canonicalSet Λ := by
  rintro _ ⟨a,ha,rfl⟩
  exact CanonicalData.diag_mem hΛ ha

theorem C_subset_S (hΛ : 1 ≤ Λ) : C Λ ⊆ S Λ :=
  (C_subset hΛ).trans (canonicalSet_strict (zero_lt_one.trans_le hΛ) (by linarith))

theorem delta_eq_iInf (Λ : ℝ) :
    delta Λ = ⨅ p : ↥(C Λ) × ↥((S Λ)ᶜ), ‖p.1.val - p.2.val‖ := by
  change sInf (pairDistances (C Λ) (S Λ)ᶜ) = sInf (range _)
  congr 1
  ext r
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),(dist_eq_norm x y).symm⟩
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact ⟨x.val,x.property,y.val,y.property,dist_eq_norm _ _⟩

theorem delta_pos (hΛ : 1 ≤ Λ) : 0 < delta Λ :=
  compact_separation_pos (C_compact hΛ) (S_open Λ) (C_subset_S hΛ) (C_nonempty hΛ)
    (exterior_nonempty Λ)

theorem delta_le_one (hΛ : 1 ≤ Λ) : delta Λ ≤ 1 := by
  have hd : delta Λ ≤ dist eta 0 := separation_le_dist (eta_mem_C hΛ) (zero_notMem_S Λ)
  rw [dist_zero_right,Submodule.coe_norm,eta_norm] at hd
  exact hd

theorem delta_le_norm (hz : z ∉ S Λ) {u : Sym 4} (hu : u ∈ C Λ) : delta Λ ≤ ‖u-z‖ :=
  (separation_le_dist hu (show z ∈ (S Λ)ᶜ from hz)).trans_eq (dist_eq_norm _ _)

theorem C_lipschitz (Λ : ℝ) : LipschitzWith 1 (fun z => infDist z (C Λ)) :=
  lipschitz_infDist_pt _

theorem mem_K_iff :
    z ∈ K Λ ↔ (⨅ u : C Λ, ‖z-u.val‖) ≤ delta Λ / 2 := by
  simp only [K,mem_setOf,infDist_eq_iInf,dist_eq_norm]

theorem mem_K_iff_exists (hΛ : 1 ≤ Λ) :
    z ∈ K Λ ↔ ∃ u ∈ C Λ, ‖z-u‖ ≤ delta Λ / 2 := by
  obtain ⟨x,hx,he⟩ := (C_compact hΛ).exists_infDist_eq_dist (C_nonempty hΛ) z
  constructor
  · intro hz
    refine ⟨x,hx,?_⟩
    rw [← dist_eq_norm,← he]
    exact hz
  · rintro ⟨u,hu,hl⟩
    rw [← dist_eq_norm] at hl
    exact (infDist_le_dist_of_mem hu).trans hl

theorem C_subset_K (hΛ : 1 ≤ Λ) : C Λ ⊆ K Λ := by
  intro z hz
  change infDist z (C Λ) ≤ delta Λ / 2
  rw [infDist_zero_of_mem hz]
  exact (half_pos (delta_pos hΛ)).le

theorem K_subset_S (hΛ : 1 ≤ Λ) : K Λ ⊆ S Λ := by
  intro z hz
  by_contra hn
  have he : delta Λ ≤ infDist z (C Λ) := (le_infDist (C_nonempty hΛ)).mpr fun u hu =>
    (separation_le_dist hu (show z ∈ (S Λ)ᶜ from hn)).trans_eq (dist_comm _ _)
  exact (half_lt_self (delta_pos hΛ)).not_ge (he.trans hz)

theorem K_subset (hΛ : 1 ≤ Λ) : K Λ ⊆ canonicalSet (2*Λ) :=
  (K_subset_S hΛ).trans (S_subset Λ)

theorem K_closed (Λ : ℝ) : IsClosed (K Λ) :=
  isClosed_le (continuous_infDist_pt _) continuous_const

theorem K_compact (hΛ : 1 ≤ Λ) : IsCompact (K Λ) :=
  (canonicalSet_compact _).of_isClosed_subset (K_closed _) (K_subset hΛ)

theorem K_nonempty (hΛ : 1 ≤ Λ) : (K Λ).Nonempty :=
  (C_nonempty hΛ).mono (C_subset_K hΛ)

def region (hΛ : 1 ≤ Λ) : Region :=
  ⟨K Λ,K_nonempty hΛ,K_compact hΛ,(K_subset hΛ).trans (canonicalSet_admissible (by linarith))⟩

theorem region_pair (hΛ : 1 ≤ Λ) :
    (region hΛ).Pair (canonical (show 1 ≤ 2*Λ from by linarith)) :=
  (K_subset_S hΛ).trans (interior_maximal (S_subset _) (S_open _))

end Curvature.Einstein.Filled
