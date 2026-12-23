import Curvature.Terminal.ReferenceBuffer.Cut
import Curvature.Terminal.ReferenceBuffer.Supply

/-!
# The common development and its restriction to a shorter interval

Steps 1 and 2 of the proof of Theorem `st:a20-reference-buffer:main`. One product of Theorem
`st:a15-common:development` based at the datum has a coefficient record on some `[0,p]`. Its
restriction to `[0,L]` is the preimage of `[0,L]` under the clock with the induced metric and the
same labels.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceBuffer

open Harmonic (X)
open Propagation (CutDevelopment)
open Restart.GraphSlab (interval lengthSup)
open Temporal (Leaf ProductConclusion)
open TimeCut (Cut restricted leafCharts leafManifold)

local notation "A₄" => 𝓡∂ 4

universe u v

section Product

variable {D : MaximalData.{u}} {b : ℝ}

/-- The conclusions of Theorem `st:a15-common:development` for one product: the normal product based
at the datum, an end atlas with weighted continuity, and the bounds of every order on all leaves. -/
structure IsCommon (Y : CutDevelopment.{u,u} D b) (H : ℕ → ℝ) : Prop where
  product : ProductConclusion A₄ Y.g Y.J.toDomain Y.t ⟨0,Y.J.zero⟩ Y.ι Y.F
  atlas : ∃ a : Y.dev.space.EndAtlas univ, a.WeightedContinuous
  bounded : ∀ (s : Y.J) (q : ℕ),
    lengthSup (Y.dev.datum s) + (Y.dev.datum s).P q ≤ ENNReal.ofReal (H q)

theorem realized_iff {H : ℕ → ℝ} :
    Restart.Realized D b H ↔ ∃ Y : CutDevelopment.{u,u} D b, IsCommon Y H :=
  ⟨fun ⟨Y,h₁,h₂,h₃⟩ => ⟨Y,h₁,h₂,h₃⟩,fun ⟨Y,h⟩ => ⟨Y,h.product,h.atlas,h.bounded⟩⟩

/-- The common development of a datum in initial coordinates with the comparison constant two and
the Ricci norm at most `1/2` has a coefficient record on some interval `[0,p]`, `0 < p ≤ b`, with
the comparison constant four and the slice constants `C_{S,i} = (4/√3)4^{3/2}` and one. -/
theorem common_record (C : InitialCoordinates D 2) (hr : Coulomb.IsRicci D.metric (1/2))
    (hb : 0 < b) {H : ℕ → ℝ} (hH : ∀ q, 0 < H q) {Y : CutDevelopment.{u,u} D b}
    (hY : IsCommon Y H) : ∃ (p : ℝ) (w : WindowConstants), 0 < p ∧ p ≤ b ∧ w.Λ = 4 ∧
      w.C_S = Coulomb.InitialFrame.sobolevConstant ∧ w.K = 1 ∧
      CoefficientWindow C Y.dev 0 p w := by
  obtain ⟨r,hr₀,hr₁,w,hw₁,hw₂,hw₃,W,-⟩ := Entry.coefficients C Y.dev Y.clock Y.admissible (b := 0)
    (c := b) (K₀ := H 0) (l := 2) (K := 1/2) (B := H)
    (fun s hs => Y.carrier.ge (Ico_subset_Icc_self hs)) (hH 0).le (fun q => (hH q).le)
    (fun s _ => (Entry.leaf_sup Y.dev s).trans_le (le_self_add.trans (hY.bounded s 0)))
    (fun s _ q => le_add_self.trans (hY.bounded s q)) ⟨le_rfl,hb⟩ one_le_two (by norm_num)
    (fun s hs => by
      have h₀ : s.val = 0 := hs.elim id fun h => absurd (Y.J.nonneg s.property) (not_le.mpr h)
      obtain rfl : s = ⟨0,Y.J.zero⟩ := Subtype.ext h₀
      obtain ⟨h₁,h₂⟩ := initial_leaf C Y.dev
      exact ⟨h₁ ▸ C.bounds.comparable,h₂ hr⟩)
  have hr₂ := hr₁.trans (min_le_left _ _)
  rw [zero_add] at W
  refine ⟨r,w,hr₀,by linarith,by rw [hw₁]; norm_num,?_,by rw [hw₃]; norm_num,W⟩
  rw [hw₂,Coulomb.InitialFrame.sobolevConstant]
  norm_num

/-- The restriction of a product to the times `[0,L]`. The map j is a smooth embedding onto the
times at most L. It preserves the clock, the labels and the initial labels, and the metric is
induced by j. -/
structure IsPrefix (Y : CutDevelopment.{u,v} D b) (L : ℝ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] (g : BilinearField (𝓡∂ 4) M) (t : M → ℝ)
    (ι : D.M → M) (F : ℝ × D.M → M) (j : M → Y.Y) : Prop where
  le : L ≤ b
  smooth : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j
  embedding : Topology.IsEmbedding j
  range : range j = {q | Y.t q ≤ L}
  clock : ∀ q, Y.t (j q) = t q
  labels : ∀ s ∈ Icc 0 L, ∀ x, j (F (s,x)) = Y.F (s,x)
  initial : ∀ x, j (ι x) = Y.ι x
  metric : g = inducedField (𝓡∂ 4) (𝓡∂ 4) j Y.g

variable (Y : CutDevelopment.{u,v} D b) {L : ℝ} (hL : 0 < L) (hb : L ≤ b)

include hb in
theorem prefix_carrier : (interval hL).carrier ⊆ Y.J.carrier :=
  (Icc_subset_Icc_right hb).trans Y.carrier.ge

/-- The literal restriction of the clock to `[0,L]` is a restriction in this sense. -/
theorem prefix_cut :
    let A := TimeCut.restrict Y.dev.space (K := (interval hL).toDomain) (prefix_carrier Y hL hb)
    letI := A.charts
    IsPrefix Y L (A.metric Y.g) (restricted Y.t (interval hL).toDomain)
      (Y.dev.cutInitial (interval hL))
      (Y.dev.product.restrict (K := (interval hL).toDomain) (prefix_carrier Y hL hb))
      Subtype.val := by
  intro A
  letI := A.charts
  refine ⟨hb,A.smooth,Topology.IsEmbedding.subtypeVal,?_,fun _ => rfl,fun s hs x =>
    Y.dev.product.restrict_val (K := (interval hL).toDomain) (prefix_carrier Y hL hb) hs x,
    fun _ => rfl,rfl⟩
  rw [Subtype.range_coe]
  refine Set.ext fun q => ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  exact Y.J.nonneg (Y.dev.space.slab.values q)

end Product

end Curvature.Terminal.ReferenceBuffer
