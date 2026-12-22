import Curvature.Optical.AngularGeometry.Fields
import Curvature.Optical.AngularGeometry.Shear

/-!
# Projected derivatives and angular variations on the slab

For `st:fm114-1:geometry`. The operators `D^P` and `𝔡` are defined by differentiation of the
projected extension, and `W`, `q`, `C`, `Z` and the action `J_{W,U}` as in the definition. In every
product chart and every chart of the angles their components are the fields of the chart calculus.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.PositivePhase

open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)
open NormalSlab

variable {J : Time.Domain} {E M G A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O) {r : ℕ}

/-! ### Definitions -/

/-- The projection `ΠX = X + g(X,T)T - g(X,N)N` onto the screen. -/
def proj (p : ℝ × M) (θ : A) : Lin (ℝ × E) (ℝ × E) := (P.jet p θ).proj

/-- The projected derivative `D^P_X F` of a covariant screen tensor field at the angle `θ`. -/
def DP (θ : A) (T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ) (p : ℝ × M) (X : ℝ × E) :
    (ℝ × E) [×r]→L[ℝ] ℝ :=
  pull (P.proj p θ) (D.covT p (fun p' => pull (P.proj p' θ) (T p')) X)

/-- The projected derivative `D^P_X Y = Π D_X Y` of a screen vector field. -/
def DV (θ : A) (Y : ℝ × M → ℝ × E) (p : ℝ × M) (X : ℝ × E) : ℝ × E := P.proj p θ (D.cov p Y X)

/-- The projected angular derivative `𝔡F` of a covariant screen tensor. -/
def dang (p : ℝ × M) (T : A → (ℝ × E) [×r]→L[ℝ] ℝ) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) :
    (ℝ × E) [×r]→L[ℝ] ℝ :=
  pull (P.proj p θ) (angular G (fun θ' => pull (P.proj p θ') (T θ')) θ ϑ)

/-- The projected angular derivative `𝔡Y = Π d_ω Y` of a screen vector. -/
def dangV (p : ℝ × M) (Y : A → ℝ × E) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) : ℝ × E :=
  P.proj p θ (angular G Y θ ϑ)

/-- `D^P` on screen covectors. -/
def DP₁ (θ : A) (a : ℝ × M → (ℝ × E) →L[ℝ] ℝ) (p : ℝ × M) (X : ℝ × E) : (ℝ × E) →L[ℝ] ℝ :=
  unone (P.DP θ (fun p' => one (a p')) p X)

/-- `D^P` on screen bilinear forms. -/
def DP₂ (θ : A) (S : ℝ × M → Form (ℝ × E)) (p : ℝ × M) (X : ℝ × E) : Form (ℝ × E) :=
  untwo (P.DP θ (fun p' => two (S p')) p X)

/-- `𝔡` on screen covectors. -/
def dang₁ (p : ℝ × M) (a : A → (ℝ × E) →L[ℝ] ℝ) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) :
    (ℝ × E) →L[ℝ] ℝ := unone (P.dang p (fun θ' => one (a θ')) θ ϑ)

/-- `𝔡` on screen bilinear forms. -/
def dang₂ (p : ℝ × M) (S : A → Form (ℝ × E)) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) :
    Form (ℝ × E) := untwo (P.dang p (fun θ' => two (S θ')) θ ϑ)

/-- The section differential `∇̸f = d_P f`. -/
def gradP (θ : A) (f : ℝ × M → ℝ) (p : ℝ × M) : (ℝ × E) →L[ℝ] ℝ :=
  (diff J f p).comp (P.proj p θ)

/-- The angular derivative `W = d_ω N`. -/
def W (p : ℝ × M) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) : ℝ × E := angular G (P.N p) θ ϑ

/-- The angular derivative `q = d_ω b`. -/
def bdot (p : ℝ × M) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) : ℝ := angular G (P.b p) θ ϑ

/-- The projected angular derivative `C = 𝔡χ`. -/
def dchi (p : ℝ × M) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) : Form (ℝ × E) :=
  P.dang₂ p (fun θ' => (P.jet p θ').chi) θ ϑ

/-- The projected angular derivative `Z = 𝔡ζ`. -/
def dzeta (p : ℝ × M) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) : (ℝ × E) →L[ℝ] ℝ :=
  P.dang₁ p (fun θ' => (P.jet p θ').zeta) θ ϑ

/-- The algebraic action `J_{W,U}` on covariant screen tensors of any rank. -/
def act (p : ℝ × M) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) (T : (ℝ × E) [×r]→L[ℝ] ℝ) :
    (ℝ × E) [×r]→L[ℝ] ℝ :=
  action (D.metric p (P.W p θ ϑ)) (P.jet p θ).U ((P.jet p θ).sharp (P.jet p θ).U) (P.W p θ ϑ) T

/-- The action `J_{W,U}` on covectors. -/
def act₁ (p : ℝ × M) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) (a : (ℝ × E) →L[ℝ] ℝ) :
    (ℝ × E) →L[ℝ] ℝ := unone (P.act p θ ϑ (one a))

/-- The action `J_{W,U}` on bilinear forms. -/
def act₂ (p : ℝ × M) (θ : A) (ϑ : TangentSpace 𝓘(ℝ,G) θ) (S : Form (ℝ × E)) :
    Form (ℝ × E) := untwo (P.act p θ ϑ (two S))

end Curvature.Optical.AngularGeometry.PositivePhase

namespace Curvature.Optical.AngularGeometry.NormalSlab

open Chart (Form Lin)

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] (D : NormalSlab J E M)

/-- The metric dual of a covector. -/
def sharp (p : ℝ × M) (a : (ℝ × E) →L[ℝ] ℝ) : ℝ × E := (D.metric p).inverse a

/-- The product `(SC)_{XY} = ∑_D S_{XD}C_{DY}` of two screen forms. -/
def mul (p : ℝ × M) (S C : Form (ℝ × E)) : Form (ℝ × E) := C.comp ((D.metric p).inverse.comp S)

/-- The product `(Sa)_X = ∑_D S_{XD}a_D` of a screen form and a screen covector. -/
def mulV (p : ℝ × M) (S : Form (ℝ × E)) (a : (ℝ × E) →L[ℝ] ℝ) : (ℝ × E) →L[ℝ] ℝ :=
  S.flip (D.sharp p a)

/-- The contraction of the slots `i` and `i.succAbove j` of a covariant tensor. -/
def contract (p : ℝ × M) {r : ℕ} (i : Fin (r+2)) (j : Fin (r+1))
    (T : (ℝ × E) [×(r+2)]→L[ℝ] ℝ) : (ℝ × E) [×r]→L[ℝ] ℝ := contr (D.metric p) i j T

end Curvature.Optical.AngularGeometry.NormalSlab

namespace Curvature.Optical.AngularGeometry.PositivePhase

open Chart (Form Lin)
open ClosedData (coords)
open Slab (side coord)
open NormalSlab

variable {J : Time.Domain} {E M G A F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {ψ : OpenPartialHomeomorph A G} {hψ : ψ ∈ maximalAtlas 𝓘(ℝ,G) ∞ A} {θ : A} {r : ℕ}

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem complete_model : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] complete_model

/-! ### The operators in charts -/

section Operators

variable {X Y : ℝ × M → ℝ × E} {X' Y' : Components E M G (ℝ × E)}
    {T : ℝ × M → (ℝ × E) [×r]→L[ℝ] ℝ} {T' : Components E M G ((ℝ × E) [×r]→L[ℝ] ℝ)}
    (hθ : θ ∈ ψ.source ∩ O)
include hθ

theorem Vector.proj (h : P.Vector hψ θ Y Y') : P.Vector hψ θ (fun p => P.proj p θ (Y p))
    (fun _ hχ q => (P.optics hχ hψ).proj q (Y' hχ q)) where
  smooth χ hχ := LocalOptics.smooth_proj.apply (h.smooth χ hχ)
  value χ hχ p hp hx := by
    rw [← h.value χ hχ p hp hx]
    exact (P.jet_chart hχ hψ hp hx hθ).proj (Y p)

theorem Tensor.bar (h : P.Tensor hψ θ T T') : P.Tensor hψ θ (fun p => pull (P.proj p θ) (T p))
    (fun _ hχ => (P.optics hχ hψ).bar (T' hχ)) where
  smooth χ hχ := Patch.Smooth.pull LocalOptics.smooth_proj (h.smooth χ hχ)
  value χ hχ p hp hx := by
    ext m
    rw [h.value χ hχ p hp hx]
    exact congrArg _ (funext fun i => (P.jet_chart hχ hψ hp hx hθ).proj (m i))

theorem Tensor.DP_value (h : P.Tensor hψ θ T T') {χ : OpenPartialHomeomorph M E}
    (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) {p : ℝ × M} (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source)
    (Z : ℝ × E) : P.DP θ T p Z = pull (frame χ p)
      ((P.optics hχ hψ).DP (T' hχ) (coords χ p,ψ θ) (frame χ p Z)) := by
  ext m
  rw [PositivePhase.DP,(h.bar hθ).covT_value hθ hχ hp hx]
  exact congrArg ((P.optics hχ hψ).covT ((P.optics hχ hψ).bar (T' hχ)) (coords χ p,ψ θ)
    (frame χ p Z)) (funext fun i => (P.jet_chart hχ hψ hp hx hθ).proj (m i))

theorem Tensor.DP (h : P.Tensor hψ θ T T') (hX : P.Vector hψ θ X X') :
    P.Tensor hψ θ (fun p => P.DP θ T p (X p))
      (fun _ hχ q => (P.optics hχ hψ).DP (T' hχ) q (X' hχ q)) where
  smooth χ hχ := Patch.Smooth.pull LocalOptics.smooth_proj
    ((LocalMetric.smooth_covT (P := (P.optics hχ hψ).toLocalMetric)
      (Patch.Smooth.pull LocalOptics.smooth_proj (h.smooth χ hχ))).apply (hX.smooth χ hχ))
  value χ hχ p hp hx := by rw [h.DP_value hθ hχ hp hx,hX.value χ hχ p hp hx]

theorem Vector.DV (h : P.Vector hψ θ Y Y') (hX : P.Vector hψ θ X X') :
    P.Vector hψ θ (fun p => P.DV θ Y p (X p))
      (fun _ hχ q => (P.optics hχ hψ).DV (Y' hχ) q (X' hχ q)) := (h.cov hθ hX).proj hθ

omit hθ in
theorem Tensor.dang {T : ℝ × M → A → (ℝ × E) [×r]→L[ℝ] ℝ}
    (h : ∀ θ ∈ ψ.source ∩ O, P.Tensor hψ θ (fun p => T p θ) T') (hθ : θ ∈ ψ.source ∩ O)
    (ϑ : TangentSpace 𝓘(ℝ,G) θ) : P.Tensor hψ θ (fun p => P.dang p (T p) θ ϑ)
      (fun _ hχ => (P.optics hχ hψ).dang (turn ψ θ ϑ) (T' hχ)) :=
  (Tensor.angular (T := fun p θ => pull (P.proj p θ) (T p θ))
    (fun θ hθ => (h θ hθ).bar hθ) hθ ϑ).bar hθ

omit hθ in
theorem Vector.dangV {Y : ℝ × M → A → ℝ × E}
    (h : ∀ θ ∈ ψ.source ∩ O, P.Vector hψ θ (fun p => Y p θ) Y') (hθ : θ ∈ ψ.source ∩ O)
    (ϑ : TangentSpace 𝓘(ℝ,G) θ) : P.Vector hψ θ (fun p => P.dangV p (Y p) θ ϑ)
      (fun _ hχ => (P.optics hχ hψ).dangV (turn ψ θ ϑ) (Y' hχ)) :=
  (Vector.angular h hθ ϑ).proj hθ

end Operators

/-! ### The coefficients in charts -/

section Coefficients

variable (hθ : θ ∈ ψ.source ∩ O)
include hθ

variable (hψ)

theorem comp_T : P.Vector hψ θ D.T (fun _ hχ => (P.optics hχ hψ).Tq) where
  smooth _ _ := LocalOptics.smooth_Tq
  value _ hχ _ hp hx := (P.jet_chart hχ hψ hp hx hθ).T

theorem comp_N : P.Vector hψ θ (fun p => P.N p θ) (fun _ hχ => (P.optics hχ hψ).N) where
  smooth _ _ := LocalOptics.smooth_N
  value _ hχ _ hp hx := (P.jet_chart hχ hψ hp hx hθ).N

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem comp_L : P.Vector hψ θ (fun p => P.L p θ) (fun _ hχ => (P.optics hχ hψ).L) where
  smooth _ _ := LocalOptics.smooth_L
  value _ hχ _ hp hx := (P.L_chart hχ hψ hp hx hθ).symm

theorem comp_B : P.Vector hψ θ (fun p => P.B p θ) (fun _ hχ => (P.optics hχ hψ).B) where
  smooth _ _ := LocalOptics.smooth_B
  value _ hχ _ hp hx := (P.jet_chart hχ hψ hp hx hθ).B

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem comp_b : P.Scalar hψ θ (fun p => P.b p θ) (fun _ hχ => (P.optics hχ hψ).b) where
  smooth _ _ := LocalOptics.smooth_b
  value _ hχ _ hp hx := (P.b_chart hχ hψ hp hx hθ).symm

theorem comp_delta : P.Scalar hψ θ (fun p => (P.jet p θ).delta)
    (fun _ hχ q => ((P.optics hχ hψ).jet q).delta) where
  smooth _ _ := LocalOptics.smooth_delta
  value _ hχ _ hp hx := (P.jet_chart hχ hψ hp hx hθ).delta

theorem comp_qn : P.Scalar hψ θ (fun p => (P.jet p θ).qn)
    (fun _ hχ q => ((P.optics hχ hψ).jet q).qn) where
  smooth _ _ := LocalOptics.smooth_qn
  value _ hχ _ hp hx := (P.jet_chart hχ hψ hp hx hθ).qn

theorem comp_d : P.Scalar hψ θ (fun p => (P.jet p θ).d)
    (fun _ hχ q => ((P.optics hχ hψ).jet q).d) where
  smooth _ _ := LocalOptics.smooth_d
  value _ hχ _ hp hx := (P.jet_chart hχ hψ hp hx hθ).d

theorem comp_nu : P.Scalar hψ θ (fun p => (P.jet p θ).nu)
    (fun _ hχ q => ((P.optics hχ hψ).jet q).nu) where
  smooth _ _ := LocalOptics.smooth_nu
  value _ hχ _ hp hx := (P.jet_chart hχ hψ hp hx hθ).nu

theorem comp_chi : P.Tensor hψ θ (fun p => two (P.jet p θ).chi)
    (fun _ hχ q => two ((P.optics hχ hψ).jet q).chi) where
  smooth _ _ := LocalOptics.screen_chi.smooth
  value _ hχ _ hp hx := ContinuousMultilinearMap.ext fun m =>
    (P.jet_chart hχ hψ hp hx hθ).chi (m 0) (m 1)

theorem comp_eta : P.Tensor hψ θ (fun p => two (P.jet p θ).eta)
    (fun _ hχ q => two ((P.optics hχ hψ).jet q).eta) where
  smooth _ _ := LocalOptics.screen_eta.smooth
  value _ hχ _ hp hx := ContinuousMultilinearMap.ext fun m =>
    (P.jet_chart hχ hψ hp hx hθ).eta (m 0) (m 1)

theorem comp_kappa : P.Tensor hψ θ (fun p => one (P.jet p θ).kappa)
    (fun _ hχ q => one ((P.optics hχ hψ).jet q).kappa) where
  smooth _ _ := LocalOptics.screen_kappa.smooth
  value _ hχ _ hp hx := ContinuousMultilinearMap.ext fun m =>
    (P.jet_chart hχ hψ hp hx hθ).kappa (m 0)

theorem comp_v : P.Tensor hψ θ (fun p => one (P.jet p θ).v)
    (fun _ hχ q => one ((P.optics hχ hψ).jet q).v) where
  smooth _ _ := LocalOptics.screen_v.smooth
  value _ hχ _ hp hx := ContinuousMultilinearMap.ext fun m =>
    (P.jet_chart hχ hψ hp hx hθ).v (m 0)

theorem comp_zeta : P.Tensor hψ θ (fun p => one (P.jet p θ).zeta)
    (fun _ hχ q => one ((P.optics hχ hψ).jet q).zeta) where
  smooth _ _ := LocalOptics.screen_zeta.smooth
  value _ hχ _ hp hx := ContinuousMultilinearMap.ext fun m =>
    (P.jet_chart hχ hψ hp hx hθ).zeta (m 0)

theorem comp_U : P.Tensor hψ θ (fun p => one (P.jet p θ).U)
    (fun _ hχ q => one ((P.optics hχ hψ).jet q).U) where
  smooth _ _ := LocalOptics.screen_U.smooth
  value _ hχ _ hp hx := ContinuousMultilinearMap.ext fun m =>
    (P.jet_chart hχ hψ hp hx hθ).U (m 0)

/-! ### The angular variations in charts -/

theorem comp_W (ϑ : TangentSpace 𝓘(ℝ,G) θ) : P.Vector hψ θ (fun p => P.W p θ ϑ)
    (fun _ hχ => (P.optics hχ hψ).W (turn ψ θ ϑ)) :=
  Vector.angular (Y := P.N) (fun _ hθ => comp_N hψ hθ) hθ ϑ

omit [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem comp_bdot (ϑ : TangentSpace 𝓘(ℝ,G) θ) : P.Scalar hψ θ (fun p => P.bdot p θ ϑ)
    (fun _ hχ => (P.optics hχ hψ).bdot (turn ψ θ ϑ)) :=
  Scalar.angular (f := P.b) (fun _ hθ => comp_b hψ hθ) hθ ϑ

theorem comp_dchi (ϑ : TangentSpace 𝓘(ℝ,G) θ) : P.Tensor hψ θ (fun p => two (P.dchi p θ ϑ))
    (fun _ hχ q => two ((P.optics hχ hψ).dchi (turn ψ θ ϑ) q)) := by
  have h := Tensor.dang (T := fun p θ => two (P.jet p θ).chi) (fun _ hθ => comp_chi hψ hθ) hθ ϑ
  simpa only [dchi,dang₂,LocalOptics.dchi,LocalOptics.dang₂,two_untwo] using h

theorem comp_dzeta (ϑ : TangentSpace 𝓘(ℝ,G) θ) : P.Tensor hψ θ (fun p => one (P.dzeta p θ ϑ))
    (fun _ hχ q => one ((P.optics hχ hψ).dzeta (turn ψ θ ϑ) q)) := by
  have h := Tensor.dang (T := fun p θ => one (P.jet p θ).zeta) (fun _ hθ => comp_zeta hψ hθ) hθ ϑ
  simpa only [dzeta,dang₁,LocalOptics.dzeta,LocalOptics.dang₁,one_unone] using h

end Coefficients

end Curvature.Optical.AngularGeometry.PositivePhase
