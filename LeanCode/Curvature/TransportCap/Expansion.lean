import Curvature.Optical.AngularGeometry.ShearTransport
import Curvature.Optical.PhaseSlab.Screen
import Curvature.TransportCap.Trace

/-!
# The transport of the null lapse and of the null expansion

The identities (2) in Definition `st:fm139-1:transport-data`, `Lb = -b d` and
`Lτ = -τ²/2 - |χ̂|² - dτ`. They hold at every point of a vacuum slab with an optical phase, the
included times contained. The first one is a row of the connection, the second one is the trace
of the screen Riccati equation.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TransportCap

open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.AngularGeometry.PositivePhase
open Optical.ClosedData (coords)
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

/-- The trace of a screen form is computed in every chart. -/
theorem trace_chart {χ : OpenPartialHomeomorph M E} (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {ψ : OpenPartialHomeomorph A G} (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A) (hp : p.1 ∈ J.carrier)
    (hx : p.2 ∈ χ.source) (hθ : θ ∈ ψ.source ∩ O) :
    tau P p θ = trace ((P.optics hχ hψ).g (coords χ p))
      ((P.optics hχ hψ).jet (coords χ p,ψ θ)).chi := by
  have hr := P.jet_chart hχ hψ hp hx hθ
  have hq := P.mem_optics hχ hψ hp hx hθ
  have hl := LocalOptics.laws hq
  obtain ⟨e,he⟩ := exists_frame P hp hθ.2
  have hs (Y : ℝ × E) : ∃ X, frame χ p X = Y :=
    ⟨(frame χ p).inverse Y,frame_inverse hχ hx Y⟩
  have hf (Y : ℝ × E) : ((P.optics hχ hψ).jet (coords χ p,ψ θ)).proj Y =
      ∑ B, (P.optics hχ hψ).g (coords χ p) Y (frame χ p (e B)) • frame χ p (e B) := by
    obtain ⟨X,rfl⟩ := hs Y
    rw [← hr.proj X]
    refine (congrArg (frame χ p) (he.proj hp hθ.2 X)).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [map_smul]
    exact congrArg (· • frame χ p (e B)) (hr.g X (e B))
  rw [he.tau hp hθ.2]
  refine Eq.trans ?_ (trace_eq (e := fun B => frame χ p (e B)) hl.invertible hl.symm hf
    hl.chi_proj_left).symm
  exact Finset.sum_congr rfl fun B _ => hr.chi (e B) (e B)

/-- The null expansion is smooth, with its expression in charts. -/
theorem comp_tau {ψ : OpenPartialHomeomorph A G} (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A)
    (hθ : θ ∈ ψ.source ∩ O) : P.Scalar hψ θ (fun p => tau P p θ) (fun _ hχ q =>
      trace ((P.optics hχ hψ).g q.1) ((P.optics hχ hψ).jet q).chi) where
  smooth _ _ := Trace.trace_smooth LocalOptics.screen_chi.smooth_two
  value _ hχ _ hp hx := trace_chart hχ hψ hp hx hθ

/-- The null expansion along the generators in terms of a trace. -/
theorem tau_trace (hv : D.Vacuum) (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    diff J (fun p => tau P p θ) p (P.L p θ) =
      -trace (D.metric p) (D.mul p (P.jet p θ).chi (P.jet p θ).chi) -
        (P.jet p θ).d * tau P p θ := by
  have h := (comp_tau (P := P) (chart_mem_maximalAtlas θ) (preferred_angle hθ)).diff_at hp hθ
    (P.L p θ)
  rw [h,tau,mul_at (P := P) hp hθ,L_at hp hθ,jet_at hp hθ,metric_at (P := P) hp hθ]
  exact Trace.expansion (chart_ricci hv (preferred_atlas p) _) (mem_point hp hθ)

/-- The trace of the square of the null second form in a frame of the screen. -/
theorem trace_frame (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {e : Fin 2 → ℝ × E}
    (he : ScreenFrame P p θ e) :
    trace (D.metric p) (D.mul p (P.jet p θ).chi (P.jet p θ).chi) =
      ∑ B, ∑ C, (P.jet p θ).chi (e B) (e C) ^ 2 := by
  have hl := P.laws hp hθ
  have hm := mul_frame (P := P) hp hθ (he.proj hp hθ) (S := (P.jet p θ).chi) (C := (P.jet p θ).chi)
    hl.chi_proj_right
  rw [he.trace hp hθ fun X Y => ?_]
  · refine Finset.sum_congr rfl fun B _ => ?_
    rw [hm]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [hl.chi_symm (e C) (e B),sq]
  · rw [hm,hm]
    exact Finset.sum_congr rfl fun C _ => congrArg (· * _) (hl.chi_proj_left X (e C))

/-- The square of the null second form splits into the trace-free part and the trace. -/
theorem trace_square (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {e : Fin 2 → ℝ × E}
    (he : ScreenFrame P p θ e) :
    trace (D.metric p) (D.mul p (P.jet p θ).chi (P.jet p θ).chi) =
      tau P p θ ^ 2 / 2 + ∑ B, ∑ C, chiHat P p θ (e B) (e C) ^ 2 := by
  have hg (B C : Fin 2) : (P.jet p θ).gamma (e B) (e C) = if B = C then 1 else 0 := by
    rw [Jet.gamma_apply]
    change D.metric p (P.proj p θ (e B)) (P.proj p θ (e C)) = _
    rw [proj_of_mem P (he.mem B),proj_of_mem P (he.mem C),he.ortho]
  rw [trace_frame hp hθ he,he.tau hp hθ]
  simp only [chiHat,sub_apply,smul_apply,smul_eq_mul,hg,Fin.sum_univ_two,he.tau hp hθ,if_true]
  norm_num
  ring

/-- The transport identity for the null expansion. -/
theorem tau_transport (hv : D.Vacuum) (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) {e : Fin 2 → ℝ × E}
    (he : ScreenFrame P p θ e) : diff J (fun p => tau P p θ) p (P.L p θ) =
      -(tau P p θ ^ 2 / 2) - ∑ B, ∑ C, chiHat P p θ (e B) (e C) ^ 2 -
        (P.jet p θ).d * tau P p θ := by
  rw [tau_trace hv hp hθ,trace_square hp hθ he]
  ring

/-- The transport identity `Lb = -b d` for the null lapse. -/
theorem lapse_transport (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) :
    diff J (fun p => P.b p θ) p (P.L p θ) = -(P.b p θ * (P.jet p θ).d) := by
  rw [diff_b hp hθ (P.L p θ),L_at hp hθ,b_at hp hθ,jet_at hp hθ]
  exact LocalOptics.transport_b (mem_point hp hθ)

end Curvature.TransportCap
