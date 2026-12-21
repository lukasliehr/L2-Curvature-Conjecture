import Curvature.Weighted.Elliptic.Critical.Outer.Pointwise

/-!
# The scalar equation beyond twice the comparison radius

The end partition member equals the solution on this open exterior.
The operator uses derivatives on the original end. Restriction and
locality identify those derivatives in the actual equation.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic.AtlasData

open Harmonic (metricMatrix)
open Outer (expansion operator_product)
local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
    (A : AtlasData hg) (i : Fin A.ne) {V f : M → ℝ} {b : A.Energy} {R : ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
theorem piece_outer (hR : A.R₀ ≤ R) (u : M → ℝ) {x : X} (hx : x ∈ exterior (2*R)) :
    A.scalarPiece u (.inl i) x = u ((A.ends i).symm x) := by
  have ht := A.outer_target i hR hx
  have hp : (A.ends i).symm x ∈ Green.endTail (A.ends i) (2*A.R₀) := by
    refine ⟨(A.ends i).map_target ht,?_⟩
    rw [mem_preimage,(A.ends i).right_inv ht]
    exact A.outer_mono hR hx
  rw [A.scalarPiece_on _ _ ht]
  exact (congrArg (· * u ((A.ends i).symm x)) (A.plateau i _ hp)).trans (one_mul _)

theorem outer_equation (hV : A.Potential V) (hR : A.R₀ ≤ R)
    (hsol : A.EnergySolution V f b) (L : ℝ) :
    let c := A.ends i
    let U := b.value ∘ c.symm
    let z := A.scalarPiece b.value (.inl i)
    ∀ᵐ x ∂vol (exterior (2*R)), A.endJ i V (truncate z L) x =
      expansion (metricMatrix c g) L x (f (c.symm x)) (gradient (target c) U x) (U x) := by
  let c := A.ends i
  let U := b.value ∘ c.symm
  let z := A.scalarPiece b.value (.inl i)
  let η := outerCut L
  let G := metricMatrix c g
  let v := V ∘ c.symm
  let Ω := exterior (2*R)
  have hs : Ω ≤ target c := A.outer_target i hR
  have ht : target c = exterior A.R₀ := TopologicalSpace.Opens.ext (A.end_target i)
  have hc : c ∈ maximalAtlas I ∞ M := A.end_atlas i
  have h₀ := hsol.local_two hV
  have hu : LocalSobolev (target c) 2 U := h₀ c hc
  have hz : LocalSobolev (target c) 2 z :=
    (A.scalarPiece_local h₀ (.inl i)).restrict le_top
  have hη := (outerCut_smooth L).contDiffOn (s := ((target c) : Set X))
  have hz' : LocalSobolev (target c) 2 (η*z) := hz.mul_smooth hη
  have hu' : LocalSobolev (target c) 2 (η*U) := hu.mul_smooth hη
  have he : η*z =ᵐ[vol Ω] η*U := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact congrArg (η x * ·) (A.piece_outer i hR b.value hx)
  have hl := (Geometric.laplace_restrict G hz' hs).symm.trans
    ((Geometric.laplace_congr G (hz'.restrict hs) he).trans (Geometric.laplace_restrict G hu' hs))
  have hf : Geometric.operator (target c) G v U =ᵐ[vol (target c)] f ∘ c.symm :=
    (operator_chart_any hg h₀ c hc).symm.trans
      ((chart_ae hg hc).mp (ae_restrict_of_ae (hsol.operator_eq hV).symm))
  have hp := operator_product G v (fun x hx => (Harmonic.metricMatrix_two hg hc).symm x hx)
    hu (outerCut_smooth L)
  have hm := ae_mono (Measure.restrict_mono_set (volume : Measure X) (show (Ω:Set X) ⊆ target c from hs))
  change ∀ᵐ x ∂vol Ω, Geometric.operator (exterior A.R₀) G v (η*z) x =
    expansion G L x _ _ _
  rw [← ht]
  filter_upwards [he,hl,hf.filter_mono hm,hp.filter_mono hm] with x hx hl' hf' hp'
  have he' : Geometric.operator (target c) G v (η*z) x =
      Geometric.operator (target c) G v (η*U) x := by
    rw [Geometric.operator,Geometric.operator,hl',hx]
  rw [he',hp',hf']
  rfl

end Curvature.Weighted.Elliptic.AtlasData
