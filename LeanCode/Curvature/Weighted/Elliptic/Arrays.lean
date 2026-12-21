import Curvature.Weighted.Elliptic.Gluing
import Curvature.Weighted.Locality

/-!
# Local derivatives of scalar and tensor partition arrays

`st:fd016-1:ae-arrays`. The zero extensions are global local
Sobolev functions. For scalar classes, the converse follows by
division on the positivity patches and smooth coordinate changes.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

namespace CoreAtlas
variable (A : CoreAtlas M) {a b s : ℕ} {u : M → ℝ} {T : Tensor.Field X M a b}

theorem cutoff_smooth (q : A.Index) :
    ContDiffOn ℝ ∞ (A.ζ q ∘ (A.chart q).symm) (A.chart q).target :=
  contMDiffOn_iff_contDiffOn.mp ((A.smooth q).comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas (A.atlas q)))

theorem piece_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q : A.Index) {v : X → E} (hv : LocalSobolev (target (A.chart q)) s v) :
    LocalSobolev ⊤ s (A.piece q v) := by
  refine (hv.mul_smooth (A.cutoff_smooth q)).extend_closed (A.closed_image q)
    (A.image_target q) ?_
  filter_upwards [ae_restrict_mem ((A.chart q).open_target.measurableSet.diff
    (A.closed_image q).measurableSet)] with x hx
  exact (A.piece_on q v hx.1).symm.trans (A.piece_off q v hx.2)

theorem scalarPiece_local (hu : LocalScalar s u) (q : A.Index) :
    LocalSobolev ⊤ s (A.scalarPiece u q) :=
  A.piece_local q (hu _ (A.atlas q))

theorem tensorPiece_local (hT : LocalTensor s T) (q : A.Index) :
    LocalSobolev ⊤ s (A.tensorPiece T q) :=
  A.piece_local q (hT _ (A.atlas q))

theorem tensorPiece_off (T : Tensor.Field X M a b) (q : A.Index) :
    A.tensorPiece T q =ᵐ[volume.restrict (A.chart q '' tsupport (A.ζ q))ᶜ] 0 :=
  (ae_restrict_mem (A.closed_image q).measurableSet.compl).mono fun _ hx =>
    A.piece_off q _ hx

/-- Division needs only the open positivity patch of a single partition member. -/
theorem local_of_pieces (hs : s ≤ 2) (hu : ∀ q, LocalSobolev ⊤ s (A.scalarPiece u q)) :
    LocalScalar s u := by
  intro c hc
  refine LocalSobolev.of_local fun x hx => ?_
  obtain ⟨q,hq⟩ := A.positive_cutoff (c.symm x)
  let d := A.chart q
  let P := c.symm.trans d
  let η := A.ζ q ∘ c.symm
  have hd := A.atlas q
  have hη : ContDiffOn ℝ ∞ η c.target :=
    contMDiffOn_iff_contDiffOn.mp ((A.smooth q).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas hc))
  let U : Region := ⟨c.target ∩ η ⁻¹' Ioi 0,
    hη.continuousOn.isOpen_inter_preimage c.open_target isOpen_Ioi⟩
  have hU : (U : Set X) ⊆ P.source :=
    fun _ hy => ⟨hy.1,A.support_source q (subset_tsupport _ (show 0 < η _ from hy.2).ne')⟩
  refine ⟨U,⟨hx,hq⟩,inter_subset_left,?_⟩
  have h₁ := (hu q).comp_open hs (P := P) (U := U) (transition hc hd)
    (transition hd hc) hU (fun _ _ => trivial)
  have hi : ContDiffOn ℝ ∞ (fun y => (η y)⁻¹) U :=
    (hη.mono inter_subset_left).inv fun y hy => (show 0 < η y from hy.2).ne'
  apply (h₁.mul_smooth hi).congr
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with y hy
  have hm : c.symm y ∈ (A.chart q).source := (hU hy).2
  change (η y)⁻¹ * A.scalarPiece u q (A.chart q (c.symm y)) = u (c.symm y)
  rw [A.scalarPiece_on q u ((A.chart q).map_source hm),(A.chart q).left_inv hm]
  exact inv_mul_cancel_left₀ (show 0 < η y from hy.2).ne' _

end CoreAtlas
end Curvature.Weighted.Elliptic
