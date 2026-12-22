import Curvature.Optical.CutRows.Gauss
import Curvature.Optical.CutRows.Ricci
import Curvature.Optical.CutRows.Codazzi
import Curvature.Optical.CutRows.Open
import Curvature.Optical.CutRows.Closed

/-!
# Curvature contractions of an oriented optical cut

The four tangent slots, two normal slots and both one-normal rows
of `st:closure-frame:cut`. Each cut uses the same positive frame in
all contractions. Both one-normal rows are stated for every tangent
argument, so they also determine the corresponding one-forms.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

open NormalFoliation CutAmbient CutLevel
open Tensor (oneFormEquiv)

variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

attribute [local instance] CutLevel.finite

namespace CutRows

variable {C : CutLevel E M} {t v : ℝ} {Q : Box E} {A : C.ChartAt}
    {p : C.level v} {s : Screen V} {L : C.Lift p s}
    {o : Orientation ℝ V Slot} {F : Tensor V 0 4} {f : Fields C v}
    {e : Basis (Fin 2) ℝ (C.tangent p)}

structure Contractions (L : C.Lift p s) (o : Orientation ℝ V Slot) (F : Tensor V 0 4)
    (f : Fields C v) (e : Basis (Fin 2) ℝ (C.tangent p)) : Prop where
  gauss : -(L.signed o F).rho =
    C.K p e + (C.trace f.χ p * C.trace f.χBar p - C.pairing f.χ f.χBar p) / 2
  ricci : (L.signed o F).sigma = L.curl o f.κ e +
    (∑ i, ∑ j, ∑ k, L.ε o (e i) (e j) * bilinear (f.χ p) (e i) (e k) *
      bilinear (f.χBar p) (e j) (e k)) / 2
  curl : L.curl o f.κ e = L.curl o f.ζ e
  outgoing : ∀ y, ∑ i, Bel.value F (L.e (e i)).val (L.e y).val (L.e (e i)).val (s.T + s.N) =
    C.div f.χ p e y - C.dP (C.trace f.χ) p y -
      (C.trace f.χ p * oneFormEquiv _ (f.κ p) y - C.dot f.χ f.κ p y)
  incoming : ∀ y, ∑ i, Bel.value F (L.e (e i)).val (L.e y).val (L.e (e i)).val (s.T - s.N) =
    C.div f.χBar p e y - C.dP (C.trace f.χBar) p y +
      (C.trace f.χBar p * oneFormEquiv _ (f.κ p) y - C.dot f.χBar f.κ p y)

theorem Model.contractions {R : C.Realization t A Q L} (m : Model R F f)
    (he : L.PositiveFrame o e) (hw : Bel.IsWeyl s.flat F) : Contractions L o F f e :=
  ⟨m.gauss he hw,m.ricci he hw,m.curl_zeta he,fun y => (m.codazzi he.1 y).1,
    fun y => (m.codazzi he.1 y).2⟩

/-- Extend the frame traces to any tangent argument by linearity in
the second curvature slot. -/
theorem signed_traces (he : L.PositiveFrame o e) (hw : Bel.IsWeyl s.flat F) (x : C.tangent p) :
    (∑ i, Bel.value F (L.e (e i)).val (L.e x).val (L.e (e i)).val (s.T + s.N) =
      -(L.signed o F).beta x) ∧
    (∑ i, Bel.value F (L.e (e i)).val (L.e x).val (L.e (e i)).val (s.T - s.N) =
      (L.signed o F).betaBar x) := by
  let j := s.plane.subtype.comp L.e.toLinearMap
  let r (n : V) : Dual ℝ (C.tangent p) :=
    ∑ i, ((Bel.firstPair F (j (e i)) n) (j (e i))).comp j
  let b (n : V) : Dual ℝ (C.tangent p) :=
    (1/2 : ℝ) • ((Bel.firstPair F (s.T - s.N) (s.T + s.N)).flip n).comp j
  have hr (n) (y) : r n y =
      ∑ i, Bel.value F (L.e (e i)).val (L.e y).val (L.e (e i)).val n := by
    unfold r
    rw [LinearMap.sum_apply]
    rfl
  have hs := L.slots he hw
  have h₁ : r (s.T + s.N) = -b (s.T + s.N) := by
    apply e.ext
    intro i
    rw [hr]
    exact hs.outgoing i
  have h₂ : r (s.T - s.N) = b (s.T - s.N) := by
    apply e.ext
    intro i
    rw [hr]
    exact hs.incoming i
  rw [← hr,← hr,h₁,h₂]
  exact ⟨rfl,rfl⟩

end CutRows

namespace Negative.Cut

variable {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    {f : Negative a O} {t : I} {v : ℝ} (K : f.Cut t v)
    (p : (f.cutLevel t).level v)

theorem contractions {e : Basis (Fin 2) ℝ ((f.cutLevel t).tangent p)} (he : K.PositiveFrame p e) :
    letI := tangent_finite 𝓘(ℝ,ℝ × E) (t,p.val)
    CutRows.Contractions (f.cutLift t p) (K.orientation.fibre (t,p.val))
      (a.smooth.curvatureTensor (t,p.val)) K.fields e := by
  letI := tangent_finite 𝓘(ℝ,ℝ × E) (t,p.val)
  obtain ⟨X,Q,hx,hy,h,H⟩ := f.cut_patch t p
  exact (K.model h H p hx hy).contractions he (f.weyl _)

end Negative.Cut

namespace ClosedData.Cut

variable {a c t v : ℝ} {d : ClosedData a c E M} {ht : t ∈ Icc a c} (K : d.Cut ht v)
    (p : (d.cutLevel ht).level v)

theorem contractions {e : Basis (Fin 2) ℝ ((d.cutLevel ht).tangent p)} (he : K.PositiveFrame p e) :
    letI := tangent_finite 𝓘(ℝ,E) p.val
    CutRows.Contractions (d.cutLift ht p) (K.orientation.fibre (t,p.val))
      (d.cutCurvature (t,p.val)) K.fields e := by
  letI := tangent_finite 𝓘(ℝ,E) p.val
  obtain ⟨X,Q,hx,hy,h,H⟩ := d.cut_patch ht p
  exact (K.model h H p hx hy).contractions he (d.cutCurvature_weyl (d.cut_mem ht p))

end ClosedData.Cut
end Curvature.Optical
