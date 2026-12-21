import Curvature.Hilbert.NFAtlas.Layers

/-!
# The scalar entries in the metric equation

The product of lapse and second form retains the spatial weight
of the second form. For the differential of the lapse itself, start
the covariant expansion at rank one, keeping a square-integrable
weight despite the asymptotic constant in the lapse.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.ClassicalLapse
open Harmonic (X metricMatrix volumeMeasure)
open Green (Comparison closedTail endCore endTail covectorLength)
open Weighted (exterior Region)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index)
open Sobolev (classicalGradient)

namespace NFAtlas
open Mixed (derivs unitIndex subindices binomial)
open Weighted (degree)
open Sobolev (axis)

open Tensor (Field RegularOn inChart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] {N : ℕ}
    [MeasurableSpace M] [BorelSpace M] {A : Atlas M N} {d : ℝ} (F : Family A 0 d 0)
    (t : ℝ) (ht : t ∈ Icc 0 d) (i : Fin (N+1))
    {m q : ℕ} {B W : ℝ} {x : X} {p : Site} {C : ℝ} (a b : Fin 3)

def metricEntry (t : ℝ) (x : X) := metricMatrix (A.chart i) (F.g t) x a b

def kEntry (t : ℝ) (x : X) := metricMatrix (A.chart i) (F.k t) x a b

def lapseEntry (t : ℝ) := A.scalar (F.n t) i

def source (t : ℝ) (x : X) := -2 * lapseEntry F i t x * kEntry F i a b t x

theorem k_eq :
    EqOn (component (A.chart i) (F.kt t ht 0) ![a,b]) (kEntry F i a b t) (A.chart i).target := by
  intro y hy
  rw [component,Family.kt,IsRiemannian.covJets_zero,
    Tensor.inChart_ofFormField Initial.basis (A.atlas i) _ _ _ hy]
  change Curvature.Atlas.coefficients _ _ _ (RicciCoordinates.basis 3 a)
    (RicciCoordinates.basis 3 b) = _
  rw [RicciCoordinates.basis_apply,RicciCoordinates.basis_apply]
  rfl

theorem n_eq (j : Lower 0) :
    EqOn (component (A.chart i) (F.nt t ht 0) j) (lapseEntry F i t) (A.chart i).target :=
  fun _ hy => Tensor.inChart_scalar Initial.basis (A.atlas i) (F.n t) _ _ hy

theorem dn_eq (a : Fin 3) :
    EqOn (component (A.chart i) (F.nt t ht 1) (Fin.cons a Fin.elim0))
      (part a (lapseEntry F i t)) (A.chart i).target := by
  intro x hx
  have he := component_part (F.metric t ht) (A.atlas i) (nRegular F t ht 0) Fin.elim0 a hx
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at he
  refine he.symm.trans ?_
  exact DFunLike.congr_fun (((n_eq F t ht i Fin.elim0).eventuallyEq_of_mem
    ((A.chart i).open_target.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)) (axis a)

theorem n_value (hx : x ∈ Ω i) :
    ‖A.components (F.nt t ht 0) i x‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_subsingleton _ ((Fin.elim0,Fin.elim0) : Tensor.Index (Fin 3) 0 0)]
  change component (A.chart i) (F.nt t ht 0) Fin.elim0 x ^ 2 ≤ _
  rw [n_eq F t ht i Fin.elim0 (A.subset i hx)]
  exact pow_le_pow_left₀ (F.n_range t ht _).1.le (F.n_range t ht _).2 _

private theorem kWeight_ge (j : Fin (q+2)) :
    ‖A.components (F.kt t ht j.val) i x‖ ≤ kWeight F t ht i q x :=
  Finset.single_le_sum (f := fun a : Fin (q+2) => ‖A.components (F.kt t ht a.val) i x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

private theorem nWeight_ge (j : Fin (q+1)) :
    ‖A.components (F.nt t ht (j.val+1)) i x‖ ≤ nWeight F t ht i q x :=
  Finset.single_le_sum (f := fun a : Fin (q+1) => ‖A.components (F.nt t ht (a.val+1)) i x‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

theorem k_jet (hp : p.U = (A.chart i).target) (hG : MetricJet p m C (metricMatrix (A.chart i) (F.g t)))
    (hm : m ≤ q+1) :
    Jet p m (covCost C m 2 * kWeight F t ht i q p.x) (kEntry F i a b t) := by
  have he := k_eq F t ht i a b
  rw [← hp] at he
  refine (covariant_bound (p := p) (F.metric t ht) (A.atlas i) hp hG
    (kWeight_nonneg F t ht i q p.x) (kRegular F t ht 0) (kEntries F t ht i (m := m) (x := p.x) (j := 0) ?_) ![a,b]).congr he
  intro l hl
  exact kWeight_ge F t ht i (x := p.x) (q := q) ⟨0+l,by omega⟩

include ht in
theorem n_jet (hp : p.U = (A.chart i).target) (hx : p.x ∈ Ω i)
    (hG : MetricJet p m C (metricMatrix (A.chart i) (F.g t)))
    (hm : m ≤ q+1) (hB : 1 ≤ B) (h : Inputs F q B) :
    Jet p m (covCost C m 0 * B) (lapseEntry F i t) := by
  have he := n_eq F t ht i Fin.elim0
  rw [← hp] at he
  refine (covariant_bound (p := p) (F.metric t ht) (A.atlas i) hp hG
    (zero_le_one.trans hB) (nRegular F t ht 0) (nEntries F t ht i (m := m) (x := p.x) (j := 0) ?_) Fin.elim0).congr he
  intro l hl
  by_cases hz : 0+l = 0
  · rw [hz]; exact (n_value F t ht i hx).trans hB
  exact ((h t ht i).2 _ (by omega) (by omega)).1 _ hx

theorem dn_jet (hp : p.U = (A.chart i).target) (hG : MetricJet p q C (metricMatrix (A.chart i) (F.g t))) :
    Jet p q (covCost C q 1 * nWeight F t ht i q p.x) (part a (lapseEntry F i t)) := by
  have he := dn_eq F t ht i a
  rw [← hp] at he
  refine (covariant_bound (p := p) (F.metric t ht) (A.atlas i) hp hG
    (nWeight_nonneg F t ht i q p.x) (nRegular F t ht 1) (nEntries F t ht i (m := q) (x := p.x) (j := 1) ?_) (Fin.cons a Fin.elim0)).congr he
  intro l hl
  rw [add_comm 1 l]
  exact nWeight_ge F t ht i (x := p.x) (q := q) ⟨l,by omega⟩

def sourceCost (C B : ℝ) (m : ℕ) :=
  2^m * (|(-2:ℝ)| * (covCost C m 0 * B)) * covCost C m 2

theorem sourceCost_nonneg (hC : 0 ≤ C) (hB : 0 ≤ B) (m : ℕ) : 0 ≤ sourceCost C B m := by
  have h₀ := zero_le_one.trans (covCost_one hC m 0)
  have h₂ := zero_le_one.trans (covCost_one hC m 2)
  unfold sourceCost
  positivity

theorem source_jet (hp : p.U = (A.chart i).target) (hx : p.x ∈ Ω i)
    (hG : MetricJet p m C (metricMatrix (A.chart i) (F.g t)))
    (hm : m ≤ q+1) (hB : 1 ≤ B) (h : Inputs F q B) :
    Jet p m (sourceCost C B m * kWeight F t ht i q p.x) (source F i a b t) := by
  refine (((n_jet F t ht i hp hx hG hm hB h).smul (-2)).mul
    (k_jet F t ht i a b hp hG hm)).mono ?_
  rw [sourceCost,mul_assoc _ (covCost _ _ 2)]

end NFAtlas
end Curvature.ClassicalLapse
