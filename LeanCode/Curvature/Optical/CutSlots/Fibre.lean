import Curvature.Optical.Cut.Basic
import Curvature.Optical.Contraction.Orientation

/-!
# Vacuum slots in an arbitrary positive orthonormal tangent basis

Fibre argument for `st:ff098-1:slots`. The two middle columns of the
Lorentz basis are the given tangent vectors. We use the signed block
reconstruction for the spatial curvature and the full left dual for
the oriented scalar.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.CutLevel

open Bel.Null (axis Index incoming outgoing)
open ScreenAlgebra (delta)
open Contraction (scalar)

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {C : CutLevel E M} {v : ℝ} {p : C.level v}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {s : Screen V} {o : Orientation ℝ V Slot} {F : Tensor V 0 4}

namespace Lift

variable (L : C.Lift p s)

theorem oriented_basis (o : Orientation ℝ V Slot) :
    ∃ e : Basis Index ℝ (C.tangent p), L.PositiveFrame o e := by
  obtain ⟨e,he,ho⟩ := L.valid.oriented_basis L.dim o
  refine ⟨e.map L.e.symm,?_,?_⟩
  · intro i j
    rw [ContinuousLinearMap.toBilinForm_apply,Basis.map_apply,Basis.map_apply,← L.metric,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact he i j
  · rw [L.ε_apply,Basis.map_apply,Basis.map_apply,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    exact ho

theorem mapped_frame {e : Basis Index ℝ (C.tangent p)} (he : L.PositiveFrame o e) :
    Observer.OrthoFrame s.gamma (e.map L.e) ∧
      Bel.volume s.flat o ![s.T,s.N,((e.map L.e) 0).val,((e.map L.e) 1).val] = 1 := by
  refine ⟨fun i j => ?_,(L.ε_apply o (e 0) (e 1)).symm.trans he.2⟩
  rw [Basis.map_apply,Basis.map_apply,L.metric]
  exact he.1 i j

end Lift

/-- Smooth local extensions of all basis vectors, with no frame condition
imposed away from the point. -/
theorem extend_basis (e : Basis Index ℝ (C.tangent p)) :
    letI := (C.embedded v).charted
    letI := (C.embedded v).manifold
    ∃ (W : Set (C.level v)) (X : Index → C.TangentField v), IsOpen W ∧ p ∈ W ∧
      ∀ i, SmoothOn (X i) W ∧ X i p = e i := by
  letI := (C.embedded v).charted
  letI := (C.embedded v).manifold
  let χ := chartAt Plane p
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ,Plane)) (n := ∞) p
  have hp := mem_chart_source Plane p
  let u := fun i => Atlas.differential hχ hp (e i)
  refine ⟨χ.source,fun i => Atlas.constantField χ (u i),χ.open_source,hp,fun i =>
    ⟨Atlas.constantField_smooth hχ _,?_⟩⟩
  apply (Atlas.differential hχ hp).injective
  rw [← Atlas.vectorCoords_apply hχ hp]
  exact Atlas.constantField_coords hχ (u i) (χ.map_source hp)

/-- The four contractions with the two covariant normalizations of β. -/
structure Slots (s : Screen V) (o : Orientation ℝ V Slot) (F : Tensor V 0 4)
    (e : Index → V) : Prop where
  spatial : Bel.value F (e 0) (e 1) (e 0) (e 1) = -scalar s F
  dual : Bel.value F (e 0) (e 1) (s.T - s.N) (s.T + s.N) =
    2 * scalar s (Bel.leftDual s.flat o F)
  outgoing : ∀ i, ∑ j, Bel.value F (e j) (e i) (e j) (s.T + s.N) =
    -((1/2) * Bel.value F (e i) (s.T + s.N) (s.T - s.N) (s.T + s.N))
  incoming : ∀ i, ∑ j, Bel.value F (e j) (e i) (e j) (s.T - s.N) =
    (1/2) * Bel.value F (e i) (s.T - s.N) (s.T - s.N) (s.T + s.N)

private theorem spatial {b : Basis Slot ℝ V} (h : Bel.IsWeyl s.flat F)
    (hb : Observer.LorentzFrame s.flat.toLinearMap b 0) :
    Bel.value F (axis b 0) (axis b 1) (axis b 0) (axis b 1) = -Bel.Null.rho b F := by
  obtain ⟨he,_⟩ := (h.entries hb).decomposition
  change Bel.value F (b 1) (b 2) (b 1) (b 2) = _
  rw [← Bel.entries_apply,Bel.Null.rho_eq b h.toPairSkew,he]
  rfl

theorem Lift.slots (L : C.Lift p s) {e : Basis Index ℝ (C.tangent p)}
    (he : L.PositiveFrame o e) (h : Bel.IsWeyl s.flat F) :
    Slots s o F (fun i => (L.e (e i)).val) := by
  obtain ⟨ha,hv⟩ := L.mapped_frame he
  obtain ⟨b,hb,hT,hN,hx⟩ := Contraction.adapted L.valid ha L.dim
  have ho : b.orientation = o := ScreenAlgebra.orientation hb (by rw [hT,hN,hx,hx,hv])
  have hi := ScreenAlgebra.identities h hb ho
  have hs := spatial h hb
  have hd := hi.dual 0 1
  rw [ScreenAlgebra.epsilon_eq hb ho,show Bel.Null.J 0 1 = 1 from rfl,mul_one] at hd
  have hβ (i : Index) : ∑ j, Bel.value F (axis b j) (axis b i) (axis b j) (outgoing b) =
      -Bel.Null.beta b F i := by
    simp_rw [hi.beta]
    fin_cases i <;> simp [ScreenAlgebra.delta] <;> ring
  have hβ' := hi.trace
  simp only [Bel.Null.sigma,Bel.Null.rho,Bel.Null.beta,Bel.Null.betaBar,incoming,outgoing,
    hT,hN,hx,Basis.map_apply] at hs hd hβ hβ'
  exact ⟨hs,hd,hβ,hβ'⟩

end Curvature.Optical.CutLevel
