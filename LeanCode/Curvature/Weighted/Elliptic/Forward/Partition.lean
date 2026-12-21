import Curvature.Weighted.Elliptic.Forward.Linear
import Curvature.Weighted.Elliptic.CentralEmbedding

/-!
# Decomposing the scalar operator on the partition

For Theorem 16.25(1), decompose the Laplace part of the actual
operator. Each summand is zero off the support of its cutoff. In the
assigned chart it is the Laplace part of the global Euclidean piece,
using only the values of the coefficients in the chart.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix volumeMeasure)
open Harmonic.Buffered (symbols)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

section Operator
variable [MeasurableSpace M] [BorelSpace M] {u : M → ℝ} (hg : IsRiemannian I g)

omit [ConnectedSpace M] in
theorem operator_measurable {V : M → ℝ} (hV : Green.LocalLp (volumeMeasure hg) univ 2 V)
    (hu : LocalScalar 2 u) : AEStronglyMeasurable (operator hg V u) (volumeMeasure hg) :=
  measurable_of_charts hg fun c hc => (operator_in_chart hg hV hu c hc).2.aestronglyMeasurable

omit [ConnectedSpace M] [T2Space M] in
theorem operator_vanish (hu : LocalScalar 2 u) {K : Set M} (hK : IsClosed K)
    (hz : ∀ p ∉ K, u p = 0) : ∀ᵐ p ∂volumeMeasure hg, p ∉ K → operator hg 0 u p = 0 := by
  apply Hilbert.ManifoldEnergy.ae_of_charts hg
  intro c hc
  let O : Region := ⟨c.target ∩ c.symm ⁻¹' Kᶜ,
    c.continuousOn_symm.isOpen_inter_preimage c.open_target hK.isOpen_compl⟩
  have he : u ∘ c.symm =ᵐ[vol O] 0 := (ae_restrict_mem O.isOpen.measurableSet).mono
    fun _ hx => hz _ hx.2
  have hd := (ae_restrict_iff' O.isOpen.measurableSet).mp
    (Geometric.laplace_vanish (metricMatrix c g) (hu c hc) (U := O) (fun _ hx => hx.1) he)
  filter_upwards [operator_chart_any hg (V := 0) hu c hc,ae_restrict_mem c.open_target.measurableSet,
    ae_restrict_of_ae hd] with x hx hx' hd' h₀
  change (operator hg 0 u ∘ c.symm) x = 0
  rw [hx]
  simp [Operator.localJ,Geometric.operator,hd' ⟨hx',h₀⟩]

omit [ConnectedSpace M] [T2Space M] in
theorem operator_sum {ι : Type*} (V : M → ℝ) (s : Finset ι) (v : ι → M → ℝ)
    (hu : LocalScalar 2 u) (hv : ∀ i, LocalScalar 2 (v i)) :
    LocalScalar 2 (∑ i ∈ s, v i) ∧ operator hg V (∑ i ∈ s, v i) =ᵐ[volumeMeasure hg]
      ∑ i ∈ s, operator hg V (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty,zero_smul] using
      And.intro (hu.const_smul 0) (operator_smul hg V hu 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ⟨(hv i).add ih.1,(operator_add hg V (hv i) ih.1).trans (EventuallyEq.rfl.add ih.2)⟩

end Operator

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M] (A : AtlasData hg) {u : M → ℝ}

def partOp (u : M → ℝ) (q : A.Index) : M → ℝ :=
  operator hg 0 (fun p => A.ζ q p * u p)

theorem partOp_measurable (hu : LocalScalar 2 u) (q : A.Index) :
    AEStronglyMeasurable (A.partOp u q) A.μ :=
  operator_measurable hg (fun _ _ _ => MemLp.zero) (hu.mul_smooth (A.smooth q))

theorem partOp_support (hu : LocalScalar 2 u) (q : A.Index) :
    ∀ᵐ p ∂A.μ, p ∉ tsupport (A.ζ q) → A.partOp u q p = 0 :=
  operator_vanish hg (hu.mul_smooth (A.smooth q)) (isClosed_tsupport _)
    fun _ hp => by rw [image_eq_zero_of_notMem_tsupport hp,zero_mul]

theorem partOp_sum (hu : LocalScalar 2 u) :
    operator hg 0 u =ᵐ[A.μ] ∑ q, A.partOp u q := by
  have he : (∑ q, (fun p => A.ζ q p * u p)) = u := by
    funext p
    rw [Finset.sum_apply,← Finset.sum_mul,A.partition,one_mul]
  have hh := (operator_sum hg 0 Finset.univ _ hu (fun q => hu.mul_smooth (A.smooth q))).2
  rw [he] at hh
  exact hh

omit [MeasurableSpace M] [BorelSpace M] in
theorem partOp_chart (hu : LocalScalar 2 u) (q : A.Index) :
    A.partOp u q ∘ (A.chart q).symm =ᵐ[volume.restrict (A.chart q).target]
      -Geometric.laplace ⊤ (metricMatrix (A.chart q) g) (A.scalarPiece u q) := by
  let c := A.chart q
  let v := fun p => A.ζ q p * u p
  have hv : LocalScalar 2 v := hu.mul_smooth (A.smooth q)
  have he : v ∘ c.symm =ᵐ[vol (target c)] A.scalarPiece u q :=
    (ae_restrict_mem c.open_target.measurableSet).mono fun _ hx => (A.scalarPiece_on q u hx).symm
  have hd := (Geometric.laplace_congr (metricMatrix c g) (hv c (A.atlas q)) he).trans
    (Geometric.laplace_restrict _ (A.scalarPiece_local hu q) le_top)
  filter_upwards [operator_chart_any hg (V := 0) hv c (A.atlas q),hd] with x hx hd'
  change (operator hg 0 v ∘ c.symm) x = -Geometric.laplace ⊤ (metricMatrix c g) (A.scalarPiece u q) x
  rw [hx]
  simp only [Operator.localJ,Geometric.operator,Function.comp_apply,Pi.zero_apply,
    zero_mul,add_zero,hd']

end AtlasData
end Curvature.Weighted.Elliptic
