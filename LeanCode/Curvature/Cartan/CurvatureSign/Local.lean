import Curvature.Geometry.CapTransport
import Curvature.Geometry.BorelNorm.Jets

/-!
# Covariant derivatives on open subsets meeting a face

Definition 38.1 (`st:curvature-sign:conventions`). Work with a local
representative in any compatible extended chart. Two representatives
can be compared through the centre chart. Thus jets use the original
tangent space on the whole open set. Global smoothness of the input
outside that set is unnecessary.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Cap

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {p : M} {a c d : OpenPartialHomeomorph M H}

def Change.thenChange (P : Change I a c p) (Q : Change I c d p) (hp : p ∈ a.source) :
    Change I a d p where
  domain := P.domain ∩ P.f ⁻¹' Q.domain
  f := Q.f ∘ P.f
  open_domain := P.smooth.continuousOn.isOpen_inter_preimage P.open_domain Q.open_domain
  mem := ⟨P.mem,by rw [mem_preimage,P.agrees p hp P.mem]; exact Q.mem⟩
  smooth := Q.smooth.comp (P.smooth.mono inter_subset_left) (fun _ hx => hx.2)
  mapsTo q hq h := Q.mapsTo q (P.mapsTo q hq h.1) (by rw [← P.agrees q hq h.1]; exact h.2)
  agrees q hq h := by
    rw [Function.comp_apply,P.agrees q hq h.1]
    exact Q.agrees q (P.mapsTo q hq h.1) (by rw [← P.agrees q hq h.1]; exact h.2)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [Fintype ι] [DecidableEq ι] {r s : ℕ} {U : Set M}
    {g : BilinearField I M} {b : Basis ι ℝ E} {F : Ambient I M r s}
    {A B : SmoothChart I M} (ha : HasChartExtensions I I (id : M → M))

/-- The extension convention at a single point. -/
def LocalRep (g : BilinearField I M) (b : Basis ι ℝ E) (F : Ambient I M r s) (p : M) :=
  Σ A : SmoothChart I M, Rep A g b F p

def RegularOn (g : BilinearField I M) (b : Basis ι ℝ E) (F : Ambient I M r s) (U : Set M) :=
  ∀ p ∈ U, Nonempty (LocalRep g b F p)

theorem regularOn_of_global (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)
    (hF : Coarea.RegularTensor I b ∞ F) (U : Set M) : RegularOn g b F U := by
  intro p _
  exact ⟨⟨preferred ha p,chosen ha hg hF p⟩⟩

/-- Totalize outside the smooth locus. At a represented point the
formula below holds for every possible choice of representatives. -/
def localDerivative (g : BilinearField I M) (b : Basis ι ℝ E) (F : Ambient I M r s) :
    Ambient I M r (s + 1) := by
  classical
  exact fun p => if h : Nonempty (LocalRep g b F p) then (Classical.choice h).2.value ha else 0

namespace Rep

variable (R : Rep A g b F p)

theorem localDerivative_eq : localDerivative ha g b F p = R.value ha := by
  classical
  have h : Nonempty (LocalRep g b F p) := ⟨⟨A,R⟩⟩
  rw [localDerivative,dif_pos h]
  let C := (Classical.choice h).1
  let T := (Classical.choice h).2
  exact T.value_eq R ha
    (((C.toCenter p T.source).some).thenChange (A.fromCenter p R.source).some T.source)
    (((A.toCenter p R.source).some).thenChange (C.fromCenter p T.source).some R.source)

theorem localDerivative_agrees :
    EqOn (advance b R.metric R.tensor) (entries b (localDerivative ha g b F) A)
      ((A.chart.extend I).target ∩ R.domain) := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := (A.chart.extend I).surjOn hx.1
  rw [A.chart.extend_source] at hq
  let T := R.recenter hq hx.2
  ext i j
  rw [entries_apply b _ A ha hq,T.localDerivative_eq ha,value,LinearEquiv.apply_symm_apply]
  rfl

def localAdvance : Rep A g b (localDerivative ha g b F) p :=
  ⟨R.source,R.domain,R.mem,R.metric,advance b R.metric R.tensor,R.regular,
    R.smooth.advance R.regular b,R.metric_agrees,R.localDerivative_agrees ha⟩

end Rep

theorem RegularOn.derivative (h : RegularOn g b F U) :
    RegularOn g b (localDerivative ha g b F) U := by
  intro p hp
  obtain ⟨A,R⟩ := (h p hp).some
  exact ⟨⟨A,R.localAdvance ha⟩⟩

theorem localDerivative_global (hg : SmoothMetric I g) (hF : Coarea.RegularTensor I b ∞ F) :
    localDerivative ha g b F = derivative ha hg hF := by
  funext p
  exact (chosen ha hg hF p).localDerivative_eq ha

end Curvature.Cap
