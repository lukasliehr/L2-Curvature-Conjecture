import Curvature.LowReference.Development.Agreement
import Curvature.Terminal.ReferenceBuffer.CutFrame
import Curvature.Terminal.ReferenceBuffer.InitialEstimate
import Curvature.Terminal.ReferenceBuffer.SmallLeaf
import Curvature.Terminal.ReferenceCrossing.Initial

/-!
# Extension of a selected product by a longer framed development

For `st:a20-reference-supplier:crossing`, step 3. A framed development of the same datum on `[0,c]`
with a coefficient record and with signed phases of finite chart comparison is given, and in the
labels it has the lapse, the metric, the frame and the phases of a selected product R on `[0,T]`.
Then it is a selected product. The coefficient record gives the smooth normalized potential, which
agrees with that of R on every common leaf. The initial frame and phases, the smallness (S2) of the
initial leaf and the bound of `N_init` are those of R.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceCrossing

open Bel (ChartPoint)
open Coulomb.TimeRecord (Prefix framed_labels)
open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference.Selected (Agrees BufferNumbers SelectedProduct)
open Optical.Lapse (Framed slab)
open ReferenceBuffer (FramedSpace leaf_small record_crossing record_potential)
open Strategy.Provisional (PhasePair)

universe u v

/-- The leaves of a prefix are common leaves. -/
theorem common_leaf {S r : ℝ} {B : Framed S} {B' : Framed r} (p : Prefix B B') {t : ℝ}
    (ht : t ∈ Icc 0 r) : CommonLeaf B B' t t where
  time := ⟨ht.1,ht.2.trans p.le⟩
  time' := ht
  metric x := (p.g ⟨ht,mem_univ x⟩).symm
  second x v w := (p.k ⟨ht,mem_univ x⟩ v w).symm
  frame i x := congrArg Prod.snd (p.e i.succ ⟨ht,mem_univ x⟩).symm

variable {c₀ : Extension.Classical.Choices} {A : Extension.Classical.Setup c₀} {q : Parameters A}
    {P : InputChoices q} {N : BufferNumbers} {D : PreparedInput P} {T c : ℝ}

/-- **The extended selected product.** -/
theorem extend_selected (R : SelectedProduct.{v} N D T) (S : FramedSpace.{u} D.space c)
    {w : WindowConstants}
    (W : letI : MeasurableSpace S.M := borel S.M
         haveI : BorelSpace S.M := ⟨rfl⟩
         CoefficientWindow D.coordinates S.development 0 c w)
    (Q : PhasePair S.framed.product) {C : ℝ} (hQ : ChartComparison Q C)
    (p : Prefix S.framed.product R.product)
    (hu : ∀ σ, ∀ z ∈ slab T, ∀ θ, Q.u σ (z.1,z.2,θ) = R.phases.u σ (z.1,z.2,θ)) :
    ∃ R' : SelectedProduct.{u} N D c, Agrees R R' T := by
  letI : MeasurableSpace S.M := borel S.M
  haveI : BorelSpace S.M := ⟨rfl⟩
  obtain ⟨V,hV⟩ := record_potential W S.framed Q
  have h₀ (x : X) : ((0:ℝ),x) ∈ slab T := ⟨left_mem_Icc.mpr R.positive.le,mem_univ x⟩
  have hB : ∀ b, ∀ z ∈ slab T, V b (S.F z) = R.B b (R.F z) := fun b z hz =>
    (S.framed.potential_agreement R.framed hV.potential R.potential b).1 (common_leaf p hz.1) z.2
  let R' : SelectedProduct.{u} N D c := {
    admitted := R.admitted
    M := S.M
    positive := S.positive
    g := S.g
    t := S.t
    ι := S.ι
    F := S.F
    development := S.development
    framed := S.framed
    coefficients := ⟨_,_,record_crossing W⟩
    phases := Q
    comparison := ⟨C,hQ⟩
    B := V
    potential := hV.potential
    start_frame := fun j x =>
      (congrArg Prod.snd (p.e j.succ (h₀ x))).symm.trans (R.start_frame j x)
    start_phase := fun σ x θ => (hu σ _ (h₀ x) θ).trans (R.start_phase σ x θ)
    data := fun ε hε hd => by
      obtain ⟨hc,hs⟩ := R.data ε hε hd
      obtain ⟨hc',hl⟩ := leaf_small S.framed
      exact ⟨hc',hl (Reduction.SmallData.of_isometry (D := D.space.datum)
        (D' := R.slab.datum R.slab.zero hc) R.development.initialMap
        R.development.initial_pullback.1 R.development.initial_pullback.2 hs)⟩
    initial := (initialSum_prefix (framed_labels S.framed) (framed_labels R.framed) p
      hV.potential.smooth R.potential.smooth fun b z hz => (hB b z hz).symm).symm.trans_le
        R.initial }
  exact ⟨R',p.n.symm,p.g.symm,p.frame.symm,hB,hu⟩

end Curvature.Terminal.ReferenceCrossing
