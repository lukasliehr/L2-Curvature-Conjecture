import Curvature.Optical.AngularGeometry.CurvatureFields
import Curvature.Optical.AngularGeometry.Joint

/-!
# Smoothness of the null curvature components up to the endpoints

For `st:fm114-1:geometry`. In every product chart the components of `α`, `β` and `ρ` are those of
the chart calculus. In a vacuum `R(X,Y,B,L) = 2 vol(T,N,X,Y)σ` for screen vectors `X`, `Y`, which
gives the smoothness of `σ` for the orientation of the slab. Hence the values at an included
endpoint are the continuous limits from the open time interior.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Chart (Form Lin)
open Bel.Null (Index axis outgoing incoming)
open ClosedData (coords)
open NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

namespace LocalOptics

variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : LocalOptics V Θ}

theorem smooth_four {X Y Z U : V × Θ → V} (hX : P.Smooth X) (hY : P.Smooth Y) (hZ : P.Smooth Z)
    (hU : P.Smooth U) : P.Smooth (fun q => P.four q.1 (X q) (Y q) (Z q) (U q)) := by
  have hR : P.Smooth (fun q => P.Rop q.1) := .lift P.toLocalMetric.smooth_Rop
  exact (P.toLocalMetric.smooth_metric.apply (((hR.apply hX).apply hY).apply hU)).apply hZ

/-- The dual component from the curvature on two screen vectors. -/
theorem Frame.dual [FiniteDimensional ℝ V] {q : V × Θ} {L : V ≃ₗ[ℝ] Dual ℝ V}
    {o : Orientation ℝ V Slot} {b : Basis Slot ℝ V} (h : P.Frame q L o b)
    (hv : ∀ z ∈ P.interiorSet, Chart.ricci P.g z = 0) (hq : q ∈ P.R) (a c : Index) :
    P.four q.1 (axis b a) (axis b c) (P.B q) (P.L q) = 2 * Bel.Null.J a c * P.sigma L o q := by
  have hw := LocalMetric.weyl (P := P.toLocalMetric) hv hq.1 h.flat h.frame
  have hi := (ScreenAlgebra.identities hw h.frame h.orientation).dual a c
  rwa [LocalMetric.value_curv,h.outgoing_eq,h.incoming_eq,
    ScreenAlgebra.epsilon_eq h.frame h.orientation,← h.sigma] at hi

end LocalOptics

namespace PositivePhase

section Components

variable {ψ : OpenPartialHomeomorph A G} (hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A)
    (hθ : θ ∈ ψ.source ∩ O)
include hθ

variable {χ : OpenPartialHomeomorph M E}

omit [IsManifold 𝓘(ℝ,G) ∞ A] hθ in
theorem four_optics (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hp : p.1 ∈ J.carrier)
    (hx : p.2 ∈ χ.source) (X Y Z U : ℝ × E) : (P.optics hχ hψ).four (coords χ p)
      (frame χ p X) (frame χ p Y) (frame χ p Z) (frame χ p U) = D.four p X Y Z U :=
  D.four_frame hχ hp hx (P.open_angles ψ) X Y Z U

theorem comp_alpha : P.Tensor hψ θ (fun p => two (P.alpha p θ))
    (fun _ hχ q => two ((P.optics hχ hψ).alpha q)) where
  smooth _ _ := LocalOptics.screen_alpha.smooth
  value χ hχ p hp hx := ContinuousMultilinearMap.ext fun m => by
    have hR := P.jet_chart hχ hψ hp hx hθ
    have h₁ := P.L_chart hχ hψ hp hx hθ
    have h₂ (X : ℝ × E) : (P.optics hχ hψ).proj (coords χ p,ψ θ) (frame χ p X) =
      frame χ p (P.proj p θ X) := (hR.proj X).symm
    have h₃ := four_optics (P := P) hψ hχ hp hx (P.L p θ) (P.proj p θ (m 0)) (P.L p θ)
      (P.proj p θ (m 1))
    change P.alpha p θ (m 0) (m 1) =
      (P.optics hχ hψ).alpha (coords χ p,ψ θ) (frame χ p (m 0)) (frame χ p (m 1))
    rw [alpha_apply,LocalOptics.alpha_apply,h₁,h₂,h₂,h₃]

theorem comp_beta : P.Tensor hψ θ (fun p => one (P.beta p θ))
    (fun _ hχ q => one ((P.optics hχ hψ).beta q)) where
  smooth _ _ := LocalOptics.screen_beta.smooth
  value χ hχ p hp hx := ContinuousMultilinearMap.ext fun m => by
    have hR := P.jet_chart hχ hψ hp hx hθ
    have h₁ := P.L_chart hχ hψ hp hx hθ
    have h₂ : (P.optics hχ hψ).proj (coords χ p,ψ θ) (frame χ p (m 0)) =
      frame χ p (P.proj p θ (m 0)) := (hR.proj (m 0)).symm
    have h₃ : (P.optics hχ hψ).B (coords χ p,ψ θ) = frame χ p (P.B p θ) := hR.B.symm
    have h₄ := four_optics (P := P) hψ hχ hp hx (P.proj p θ (m 0)) (P.L p θ) (P.B p θ) (P.L p θ)
    change P.beta p θ (m 0) = (P.optics hχ hψ).beta (coords χ p,ψ θ) (frame χ p (m 0))
    rw [beta_apply,LocalOptics.beta_apply,h₁,h₂,h₃,h₄]

theorem comp_rho : P.Scalar hψ θ (fun p => P.rho p θ) (fun _ hχ => (P.optics hχ hψ).rho) where
  smooth _ _ := (Patch.Smooth.const (1/4:ℝ)).mul (LocalOptics.smooth_four LocalOptics.smooth_B
    LocalOptics.smooth_L LocalOptics.smooth_B LocalOptics.smooth_L)
  value χ hχ p hp hx := by
    have h₁ := P.L_chart hχ hψ hp hx hθ
    have h₃ : (P.optics hχ hψ).B (coords χ p,ψ θ) = frame χ p (P.B p θ) :=
      (P.jet_chart hχ hψ hp hx hθ).B.symm
    rw [LocalOptics.rho,h₁,h₃,four_optics hψ hχ hp hx]
    rfl

end Components

/-! ### The dual component -/

section Dual

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

/-- In a positive orthonormal frame the volume form is the coordinate determinant. -/
theorem Frame.volume_axis {o : Orientation ℝ (ℝ × E) Slot} {b : Basis Slot ℝ (ℝ × E)}
    (h : P.Frame o p θ b) (a c : Index) :
    Bel.volume (D.flat p) o ![D.T p,P.N p θ,axis b a,axis b c] = Bel.Null.J a c := by
  rw [← h.time,← h.normal]
  exact ScreenAlgebra.epsilon_eq (h.at hp hθ).frame (h.at hp hθ).orientation a c

/-- A screen vector in an orthonormal frame. -/
theorem Frame.expand {o : Orientation ℝ (ℝ × E) Slot} {b : Basis Slot ℝ (ℝ × E)}
    (h : P.Frame o p θ b) {X : ℝ × E} (hX : P.proj p θ X = X) :
    X = D.metric p X (b 1) • b 1 + D.metric p X (b 2) • b 2 := by
  have hL := P.laws hp hθ
  have hT : D.metric p X (b 0) = 0 := by
    rw [h.time,← hX]
    exact hL.pair_T X
  have hN : D.metric p X (b 3) = 0 := by
    rw [h.normal,← hX]
    exact hL.pair_N X
  have hx := b.sum_repr X
  have hr (i : Slot) : D.metric p X (b i) = (if i = 0 then -1 else 1) * b.repr X i := by
    conv_lhs => rw [← hx]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,h.pair]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
      (fun hh => absurd (Finset.mem_univ i) hh)]
    simp [mul_comm]
  rw [Fin.sum_univ_four] at hx
  have h0 : b.repr X 0 = 0 := by have := hr 0; rw [hT] at this; simpa using this
  have h3 : b.repr X 3 = 0 := by have := hr 3; rw [hN] at this; simpa using this.symm
  have h1 : D.metric p X (b 1) = b.repr X 1 := by rw [hr 1]; simp
  have h2 : D.metric p X (b 2) = b.repr X 2 := by rw [hr 2]; simp
  rw [h0,h3,zero_smul,zero_smul,zero_add,add_zero] at hx
  rw [h1,h2]
  exact hx.symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,G) ∞ A] hp hθ [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem volume_combination (F : AlternatingMap ℝ (ℝ × E) ℝ Slot) (T N e f : ℝ × E)
    (x y z w : ℝ) : F ![T,N,x • e + y • f,z • e + w • f] =
      x * z * F ![T,N,e,e] + x * w * F ![T,N,e,f] + (y * z * F ![T,N,f,e] +
        y * w * F ![T,N,f,f]) := by
  have h₁ (Y : ℝ × E) : ∃ g : (ℝ × E) →ₗ[ℝ] ℝ, ∀ X, F ![T,N,X,Y] = g X := by
    refine ⟨F.toMultilinearMap.toLinearMap ![T,N,0,Y] (2 : Slot),fun X => ?_⟩
    change _ = F (Function.update ![T,N,0,Y] (2 : Slot) X)
    congr 1
    funext i
    fin_cases i <;> rfl
  have h₂ (X : ℝ × E) : ∃ g : (ℝ × E) →ₗ[ℝ] ℝ, ∀ Y, F ![T,N,X,Y] = g Y := by
    refine ⟨F.toMultilinearMap.toLinearMap ![T,N,X,0] (3 : Slot),fun Y => ?_⟩
    change _ = F (Function.update ![T,N,X,0] (3 : Slot) Y)
    congr 1
    funext i
    fin_cases i <;> rfl
  obtain ⟨g,hg⟩ := h₁ (z • e + w • f)
  obtain ⟨g₁,hg₁⟩ := h₂ e
  obtain ⟨g₂,hg₂⟩ := h₂ f
  rw [hg,map_add,map_smul,map_smul,← hg,← hg]
  simp only [hg₁,hg₂,map_add,map_smul,smul_eq_mul]
  ring

/-- In a vacuum `R(X,Y,B,L) = 2 vol(T,N,X,Y)σ` for screen vectors `X` and `Y`. -/
theorem sigma_pair (hv : D.Vacuum) (o : D.Oriented) {X Y : ℝ × E} (hX : P.proj p θ X = X)
    (hY : P.proj p θ Y = Y) : D.four p X Y (P.B p θ) (P.L p θ) =
      2 * D.volume o p ![D.T p,P.N p θ,X,Y] * P.sigma o p θ := by
  obtain ⟨b,hb⟩ := exists_frame (P := P) hp hθ (o.fibre p)
  have hd (a c : Index) : D.four p (axis b a) (axis b c) (P.B p θ) (P.L p θ) =
      2 * Bel.Null.J a c * P.sigma o p θ := by
    have h := (hb.at hp hθ).dual (D.chart_ricci hv (preferred_atlas p) _) (mem_point hp hθ) a c
    rw [sigma_at hp hθ,NormalSlab.four,metric_at (P := P) hp hθ,B_at hp hθ,L_at hp hθ]
    exact h
  have hd' (a c : Index) := hb.volume_axis hp hθ a c
  have hx := hb.expand hp hθ hX
  have hy := hb.expand hp hθ hY
  have h11 := hd 0 0
  have h12 := hd 0 1
  have h21 := hd 1 0
  have h22 := hd 1 1
  rw [NormalSlab.volume,hx,hy,volume_combination]
  rw [show Bel.volume (D.flat p) (o.fibre p) ![D.T p,P.N p θ,b 1,b 1] = _ from hd' 0 0,
    show Bel.volume (D.flat p) (o.fibre p) ![D.T p,P.N p θ,b 1,b 2] = _ from hd' 0 1,
    show Bel.volume (D.flat p) (o.fibre p) ![D.T p,P.N p θ,b 2,b 1] = _ from hd' 1 0,
    show Bel.volume (D.flat p) (o.fibre p) ![D.T p,P.N p θ,b 2,b 2] = _ from hd' 1 1]
  change D.metric p (D.Rop p (b 1) (b 1) (P.L p θ)) (P.B p θ) = _ at h11
  change D.metric p (D.Rop p (b 1) (b 2) (P.L p θ)) (P.B p θ) = _ at h12
  change D.metric p (D.Rop p (b 2) (b 1) (P.L p θ)) (P.B p θ) = _ at h21
  change D.metric p (D.Rop p (b 2) (b 2) (P.L p θ)) (P.B p θ) = _ at h22
  rw [NormalSlab.four]
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,h11,h12,h21,h22]
  ring

end Dual

end PositivePhase
end Curvature.Optical.AngularGeometry
