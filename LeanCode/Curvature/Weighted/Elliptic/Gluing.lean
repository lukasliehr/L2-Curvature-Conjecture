import Curvature.Weighted.Elliptic.Measure
import Curvature.Measure.Substitution

/-!
# Gluing scalar partition classes

For `st:fd016-1:ae-hilbert`, chart compatibility is independent of
the Riemannian metric. Smoothness of the inverse transition suffices to
pull a null set back to the overlap.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
variable {c d : OpenPartialHomeomorph M X}

omit [ConnectedSpace M] [T2Space M] [IsManifold I ∞ M] [SecondCountableTopology M] in
theorem transition (hc : c ∈ maximalAtlas I ∞ M) (hd : d ∈ maximalAtlas I ∞ M) :
    ContDiffOn ℝ ∞ (c.symm.trans d) (c.symm.trans d).source :=
  contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas hd).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left) inter_subset_right)

omit [ConnectedSpace M] [T2Space M] [IsManifold I ∞ M] [SecondCountableTopology M] in
theorem overlap_ae (hc : c ∈ maximalAtlas I ∞ M) (hd : d ∈ maximalAtlas I ∞ M)
    {P : X → Prop} (hp : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂volume.restrict c.target, c.symm x ∈ d.source → P (d (c.symm x)) := by
  let T := c.symm.trans d
  have hi : ContDiffOn ℝ 1 T.symm T.target :=
    (transition hd hc).of_le (by simp)
  have he : ∀ᵐ x ∂volume.restrict T.source, P (T x) :=
    ae_iff.mpr (chart_preimage_null hi (ae_iff.mp
      (show ∀ᵐ x ∂volume.restrict T.target, P x from ae_restrict_of_ae hp)))
  rw [ae_restrict_iff' c.open_target.measurableSet]
  filter_upwards [(ae_restrict_iff' T.open_source.measurableSet).mp he] with x hx h1 h2
  exact hx ⟨h1,h2⟩

namespace CoreAtlas
variable (A : CoreAtlas M) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem piece_on (q : A.Index) (v : X → E) {x : X} (hx : x ∈ (A.chart q).target) :
    A.piece q v x = A.ζ q ((A.chart q).symm x) • v x :=
  indicator_of_mem hx _

theorem piece_off (q : A.Index) (v : X → E) {x : X}
    (hx : x ∉ A.chart q '' tsupport (A.ζ q)) : A.piece q v x = 0 := by
  by_cases ht : x ∈ (A.chart q).target
  · have hζ : A.ζ q ((A.chart q).symm x) = 0 := by
      by_contra hn
      exact hx ⟨_,subset_tsupport _ hn,(A.chart q).right_inv ht⟩
    rw [A.piece_on q v ht,hζ,zero_smul]
  · exact indicator_of_notMem ht _

theorem scalarPiece_on (q : A.Index) (u : M → ℝ) {x : X} (hx : x ∈ (A.chart q).target) :
    A.scalarPiece u q x = A.ζ q ((A.chart q).symm x) * u ((A.chart q).symm x) :=
  A.piece_on _ _ hx

/-- Each component is read only on its own chart source. -/
def assemble (z : A.Index → X → ℝ) (p : M) : ℝ :=
  ∑ q, (A.chart q).source.indicator (z q ∘ A.chart q) p

theorem assemble_scalarPiece (u : M → ℝ) : A.assemble (A.scalarPiece u) = u := by
  funext p
  calc
    _ = ∑ q, A.ζ q p * u p := by
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hp : p ∈ (A.chart q).source
      · rw [indicator_of_mem hp,Function.comp_apply,A.scalarPiece_on q u
          ((A.chart q).map_source hp),(A.chart q).left_inv hp]
      · have hz : A.ζ q p = 0 := by
          by_contra hn
          exact hp (A.support_source q (subset_tsupport _ hn))
        rw [indicator_of_notMem hp,hz,zero_mul]
    _ = _ := by rw [← Finset.sum_mul,A.partition p,one_mul]

theorem assemble_chart_ae (hc : c ∈ maximalAtlas I ∞ M) {z w : A.Index → X → ℝ}
    (he : ∀ q, z q =ᵐ[volume] w q) :
    A.assemble z ∘ c.symm =ᵐ[volume.restrict c.target] A.assemble w ∘ c.symm := by
  have h (q) := overlap_ae hc (A.atlas q) (he q)
  filter_upwards [ae_all_iff.mpr h] with x hx
  simp only [Function.comp_apply,assemble]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hp : c.symm x ∈ (A.chart q).source
  · rw [indicator_of_mem hp,indicator_of_mem hp]
    exact hx q hp
  · rw [indicator_of_notMem hp,indicator_of_notMem hp]

theorem assemble_chart_tendsto (hc : c ∈ maximalAtlas I ∞ M) {z : ℕ → A.Index → X → ℝ}
    {w : A.Index → X → ℝ}
    (ht : ∀ q, ∀ᵐ x ∂volume, Tendsto (fun n => z n q x) atTop (𝓝 (w q x))) :
    ∀ᵐ x ∂volume.restrict c.target,
      Tendsto (fun n => A.assemble (z n) (c.symm x)) atTop (𝓝 (A.assemble w (c.symm x))) := by
  have h (q) := overlap_ae hc (A.atlas q) (ht q)
  filter_upwards [ae_all_iff.mpr h] with x hx
  unfold assemble
  refine tendsto_finsetSum _ fun q _ => ?_
  by_cases hp : c.symm x ∈ (A.chart q).source
  · simp only [indicator_of_mem hp,Function.comp_apply]
    exact hx q hp
  · simp only [indicator_of_notMem hp]
    exact tendsto_const_nhds

theorem scalarPiece_tendsto (q : A.Index) {u : ℕ → M → ℝ} {w : M → ℝ}
    (ht : ∀ᵐ x ∂volume.restrict (A.chart q).target,
      Tendsto (fun n => u n ((A.chart q).symm x)) atTop (𝓝 (w ((A.chart q).symm x)))) :
    ∀ᵐ x ∂volume, Tendsto (fun n => A.scalarPiece (u n) q x) atTop (𝓝 (A.scalarPiece w q x)) := by
  filter_upwards [(ae_restrict_iff' (A.chart q).open_target.measurableSet).mp ht] with x hx
  by_cases hp : x ∈ (A.chart q).target
  · simp only [A.scalarPiece_on _ _ hp]
    exact tendsto_const_nhds.mul (hx hp)
  · simp only [scalarPiece,piece,indicator_of_notMem hp]
    exact tendsto_const_nhds

theorem normalized (z : A.Index → X → ℝ) :
    (∀ q, z q =ᵐ[volume] A.scalarPiece (A.assemble z) q) ↔
      ∃ u, ∀ q, z q =ᵐ[volume] A.scalarPiece u q := by
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨u,h⟩ q
  have he := A.assemble_chart_ae (A.atlas q) h
  rw [A.assemble_scalarPiece] at he
  exact (h q).trans (A.piece_congr q he.symm)

theorem scalarPiece_add (u v : M → ℝ) (q : A.Index) :
    A.scalarPiece (u+v) q = A.scalarPiece u q + A.scalarPiece v q := by
  funext x
  by_cases hp : x ∈ (A.chart q).target
  · simp only [A.scalarPiece_on _ _ hp,Pi.add_apply,mul_add]
  · simp [scalarPiece,piece,hp]

theorem scalarPiece_smul (t : ℝ) (u : M → ℝ) (q : A.Index) :
    A.scalarPiece (t • u) q = t • A.scalarPiece u q := by
  funext x
  by_cases hp : x ∈ (A.chart q).target
  · simp only [A.scalarPiece_on _ _ hp,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  · simp [scalarPiece,piece,hp]

theorem scalarPiece_zero (q : A.Index) : A.scalarPiece 0 q = 0 := by
  funext x
  by_cases hp : x ∈ (A.chart q).target <;> simp [scalarPiece,piece,hp]

end CoreAtlas
end Curvature.Weighted.Elliptic
