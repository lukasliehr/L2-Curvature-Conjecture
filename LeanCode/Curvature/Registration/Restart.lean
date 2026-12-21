import Curvature.Registration.Restart.Agreement
import Curvature.Registration.ProductIsometry.Cut

/-!
# Comparison on a closed strip after a smooth restart

Corollary `st:P0-match:causal:restart`. The two sets of initial data
share the same label manifold but their forms may differ at time zero.
The isometry runs from the second development to the first, with both
allowed faces and every original label retained.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)
open TimeCut (Cut restricted)

local notation "R₄" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (q : D.Forms)
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [FiniteDimensional ℝ E'] {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    [T2Space M'] [SecondCountableTopology M']
    {J' : Time.Forward} {g' : BilinearField I' M'}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d' : Development q.data I' J' g' t' ι' F')

theorem restart_isometry (hd : d.Smooth) (had : d.Admissible)
    (hd' : d'.Smooth) (had' : d'.Admissible)
    {b b' : ℝ} (hj : J.carrier = Ico 0 b) (hj' : J'.carrier = Ico 0 b')
    (s : J) (s' : J') (hs : s.val = s'.val)
    (hg : d.product.metric s.val = d'.product.metric s'.val)
    (hk : d.product.second d.space s.val = d'.product.second d'.space s'.val)
    (hp : (d.datum s).P 1 < ⊤ ∨ (d'.datum s').P 1 < ⊤) :
    ∃ (δ : ℝ) (hδ : δ ∈ Ioo 0 (min b b'-s.val)),
      let K := Time.Domain.closedInterval (lt_add_of_pos_right s.val hδ.1)
      ∃ (hK : K.carrier ⊆ J.carrier) (hK' : K.carrier ⊆ J'.carrier),
      let C := TimeCut.restrict d.space (K := K) hK
      let C' := TimeCut.restrict d'.space (K := K) hK'
      letI := C.charts
      letI := C.manifold
      letI := C'.charts
      letI := C'.manifold
      ∃ Ψ : Cut t' K ≃ₘ^∞⟮R₄,R₄⟯ Cut t K,
        HasChartExtensions R₄ R₄ Ψ ∧ HasChartExtensions R₄ R₄ Ψ.symm ∧
        inducedField R₄ R₄ Ψ (C.metric g) = C'.metric g' ∧ restricted t K ∘ Ψ = restricted t' K ∧
        ∀ (r : K) x, Ψ (d'.product.restrict (K := K) hK' (r.val,x)) =
          d.product.restrict (K := K) hK (r.val,x) := by
  have hr : s.val < min b b' :=
    lt_min (hj.le s.property).2 (hs.trans_lt (hj'.le s'.property).2)
  have ha : Ico 0 (min b b') ⊆ J.carrier :=
    (Ico_subset_Ico_right (min_le_left _ _)).trans hj.ge
  have ha' : Ico 0 (min b b') ⊆ J'.carrier :=
    (Ico_subset_Ico_right (min_le_right _ _)).trans hj'.ge
  obtain ⟨δ,hδ,he⟩ := d.restart_agreement q d' hd had hd' had' s s' hs hr ha ha' hg hk hp
  let K := Time.Domain.closedInterval (lt_add_of_pos_right s.val hδ.1)
  have hu : K.carrier ⊆ Ico 0 (min b b') := by
    intro r h
    exact ⟨(J.nonneg s.property).trans h.1,h.2.trans_lt (lt_sub_iff_add_lt'.mp hδ.2)⟩
  let hK := hu.trans ha
  let hK' := hu.trans ha'
  let C := TimeCut.restrict d.space (K := K) hK
  let C' := TimeCut.restrict d'.space (K := K) hK'
  exact ⟨δ,hδ,hK,hK',C.product_isometry C' d.space d'.space d.product d'.product hK hK'
    hd hd' d.cauchy d'.cauchy he⟩

end Curvature.Development
