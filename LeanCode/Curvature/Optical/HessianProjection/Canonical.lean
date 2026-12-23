import Curvature.Optical.HessianProjection.Divergence
import Curvature.Optical.PhaseSlab.Coefficients
import Curvature.Optical.PhaseSlab.MetricRule
import Curvature.Optical.PhaseSlab.ScreenFields
import Curvature.Optical.PhaseSlab.Slots

/-!
# Two angles, angle functions and the canonical amplitude

Definition `st:PIV-B2:setting`, the fields. A normal product `J × M` carries the smooth family
`u_θ`. The spatial normal `N = -b∇u_θ` is `PhaseSlab.normal`, the projection `Π` is `projN`, the
slice connection is `covE` (see `covE_slice`) and the slice derivative of covariant tensors is
`covS`. The angles `θ, θ'` are the angles `ω, ω'` of the text, and the length `|D|` is `gap`. The
function `1-s²` is `sinSq`. Screen tensors are extended by the projection in each slot.

The identification with the fields of `st:A-exact:notation` is in `HessianProjection.Slab`.
-/

open Filter Set Module Manifold IsManifold Function
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Canonical

open AngularGeometry AngularGeometry.NormalSlab PhaseSlab
open ClosedData (coords)
open Chart (Form Lin)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    {D : NormalSlab J E M} {O : Set A}

local notation "𝓢" => 𝓘(ℝ,E)

section Fields

variable (P : PositivePhase D G O) (p : ℝ × M) (θ θ' : A)

/-- `Φ = λu_θ-λ'u_θ'`. -/
def Φ (l l' : ℝ) : ℝ := l * P.phase θ p - l' * P.phase θ' p

/-- `s = γ(N,N')`. -/
def s : ℝ := D.slice p (PhaseSlab.normal P p θ) (PhaseSlab.normal P p θ')

/-- `q = s-1`. -/
def q : ℝ := s P p θ θ' - 1

/-- `h = 1-s²`. -/
def sinSq : ℝ := 1 - s P p θ θ' ^ 2

/-- `U = N-sN'`. -/
def U : E := PhaseSlab.normal P p θ - s P p θ θ' • PhaseSlab.normal P p θ'

/-- `V = N'-sN`. -/
def V : E := PhaseSlab.normal P p θ' - s P p θ θ' • PhaseSlab.normal P p θ

/-- `a = b⁻¹`. -/
def a : ℝ := (P.b p θ)⁻¹

/-- `D = N-N'`. -/
def diffN : E := PhaseSlab.normal P p θ - PhaseSlab.normal P p θ'

/-- The length `|D|`, denoted by `θ` in the text. -/
def gap : ℝ := D.length p (diffN P p θ θ')

/-- The slice derivative `Y ↦ ∇_YN`. -/
def nablaN : Lin E E := (covE D p fun q => PhaseSlab.normal P q θ).comp (.inr ℝ ℝ E)

/-- `Θ(Y,Z) = γ(∇_{ΠY}N,ΠZ)`. -/
def Theta : Form E :=
  (D.slice p).bilinearComp ((nablaN P p θ).comp (projN P p θ)) (projN P p θ)

/-- `α = ∇_NN`. -/
def alpha : E := nablaN P p θ (PhaseSlab.normal P p θ)

variable (D) in
/-- `𝔞 = ∇log n`. -/
def logGrad : E := D.grad p fun q => Real.log (D.n q)

/-- `𝒯 = Θ-Θ'`. -/
def Twist : Form E := Theta P p θ - Theta P p θ'

/-- The null second form `χ` in spatial slots, extended by projection. -/
def chi : Form E := (P.jet p θ).chi.bilinearComp (.inr ℝ ℝ E) (.inr ℝ ℝ E)

/-- The torsion `ζ` in spatial slots, extended by projection. -/
def zeta : Lin E ℝ := (P.jet p θ).zeta.comp (.inr ℝ ℝ E)

/-- The screen one-form `Ξ = ζ+α^♭/2`, extended by projection. -/
def Xi : Lin E ℝ := zeta P p θ + (1/2:ℝ) • (D.slice p (alpha P p θ)).comp (projN P p θ)

/-- `Z = χ'(U,U)`. -/
def Z : ℝ := chi P p θ' (U P p θ θ') (U P p θ θ')

/-- `z = Ξ'(U)`. -/
def z : ℝ := Xi P p θ' (U P p θ θ')

/-- `K = k(N',N')`. -/
def K : ℝ := D.k p (PhaseSlab.normal P p θ') (PhaseSlab.normal P p θ')

/-- `F = τ/q-Z/q²+2z/q+K`. -/
def F : ℝ := tau P p θ / q P p θ θ' - Z P p θ θ' / q P p θ θ' ^ 2 +
  2 * z P p θ θ' / q P p θ θ' + K P p θ'

/-- The canonical coefficient amplitude `𝔅 = (ia/λ')Ffg` for real functions `f, g`. The condition
`f, g ∈ C²` up to the time faces is `SlabCalculus.Regular E J 2`. -/
def amplitude (l' : ℝ) (f g : ℝ × M → ℝ) : ℂ :=
  Complex.I * a P p θ / l' * F P p θ θ' * f p * g p

/-- The set `Ω₀ = {h>0}` in the slab. -/
def domain : Set (ℝ × M) := {p | p ∈ space J M ∧ 0 < sinSq P p θ θ'}

/-- The screen differential `d_Pf`, extended by projection. -/
def screenD (f : ℝ × M → ℝ) : Lin E ℝ := ((diff J f p).comp (.inr ℝ ℝ E)).comp (projN P p θ)

/-- The projected connection `∇^P_XY = Π∇_XY`. -/
def screenNabla (Y : ℝ × M → E) : Lin E E := (covP P θ p Y).comp (.inr ℝ ℝ E)

/-- The extension of a screen covariant tensor by projection in every slot. -/
def extend {r : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : E [×r]→L[ℝ] V) :
    E [×r]→L[ℝ] V := B.compContinuousLinearMap fun _ => projN P p θ

variable (D) in
/-- The endomorphism with `γ(XY,Z) = X(Y,Z)`. -/
def endo (B : Form E) : Lin E E := (D.slice p).inverse.comp B

variable (D) in
/-- The slice derivative `∇_YB` of a covariant spatial tensor field, for instance of the zero
extension of a primed screen tensor. -/
def sliceD {r : ℕ} (B : ℝ × M → E [×r]→L[ℝ] ℝ) (Y : E) : E [×r]→L[ℝ] ℝ := covS D p B (0,Y)

/-- The covariant derivative of a screen tensor for the projected connection. -/
def tensorD {r : ℕ} (B : ℝ × M → E [×r]→L[ℝ] ℝ) (Y : E) : E [×r]→L[ℝ] ℝ :=
  covPS P θ p B (0,projN P p θ Y)

end Fields

/-! ### The divergence with the lapse -/

section Divergence

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The restriction of a spatial field to the slice at time `t`. -/
def onSlice (X : ℝ × M → E) (t : ℝ) (x : M) : TangentSpace 𝓢 x := X (t,x)

open Classical in
/-- `div_ΣX`, the divergence of the restriction of `X` to the slice for the slice metric. -/
def sliceDiv (D : NormalSlab J E M) (X : ℝ × M → E) (p : ℝ × M) : ℝ :=
  if hp : p.1 ∈ J.carrier then
    Current.divergence (D.riemannian p.1 hp).toSmoothMetric (onSlice X p.1) p.2 else 0

/-- `Div₄X = div_ΣX+γ(𝔞,X)`. -/
def div4 (D : NormalSlab J E M) (X : ℝ × M → E) (p : ℝ × M) : ℝ :=
  sliceDiv D X p + D.slice p (logGrad D p) (X p)

/-- The complex linear extension of `Div₄` to `X+iY`. -/
def complexDiv4 (D : NormalSlab J E M) (X Y : ℝ × M → E) (p : ℝ × M) : ℂ :=
  Coarea.complexPart (div4 D X p) (div4 D Y p)

/-- `X` is differentiable along the slice through `p`. -/
def SliceDiff (X : ℝ × M → E) (p : ℝ × M) : Prop :=
  MDifferentiableAt 𝓢 (𝓢).tangent (T% (onSlice X p.1)) p.2

variable {X Y : ℝ × M → E} {p : ℝ × M}

theorem sliceDiv_eq (hp : p.1 ∈ J.carrier) : sliceDiv D X p =
    Current.divergence (D.riemannian p.1 hp).toSmoothMetric (onSlice X p.1) p.2 := dif_pos hp

/-- For a smooth field, `div_ΣX` is the trace of `Y ↦ ∇_YX`. -/
theorem sliceDiv_trace (hp : p.1 ∈ J.carrier) (hX : SmoothVector J fun q => ((0:ℝ),X q)) :
    sliceDiv D X p = LinearMap.trace ℝ E ((covE D p X).comp (.inr ℝ ℝ E)).toLinearMap := by
  rw [sliceDiv_eq hp]
  refine congrArg (LinearMap.trace ℝ E) (LinearMap.ext fun v => ?_)
  exact (covE_slice D hp hX v).symm

variable (hp : p.1 ∈ J.carrier) (hX : SliceDiff X p) (hY : SliceDiff Y p)
include hp hX

/-- `Div₄(fX) = f Div₄X+X(f)`. -/
theorem div4_smul {f : ℝ × M → ℝ} (hf : MDifferentiableAt 𝓢 𝓘(ℝ,ℝ) (fun x => f (p.1,x)) p.2) :
    div4 D (fun q => f q • X q) p =
      f p * div4 D X p + mvfderiv 𝓢 (fun x => f (p.1,x)) p.2 (X p) := by
  have h := HessianProjection.divergence_smul (D.riemannian p.1 hp).toSmoothMetric
    (V := onSlice X p.1) hf hX
  rw [div4,div4,sliceDiv_eq hp,sliceDiv_eq hp,map_smul,smul_eq_mul]
  refine (congrArg (· + _) h).trans ?_
  change f p * _ + _ + _ = f p * (_ + _) + _
  rw [mul_add]
  exact add_right_comm _ _ _

include hY in
theorem div4_add : div4 D (fun q => X q + Y q) p = div4 D X p + div4 D Y p := by
  have h := HessianProjection.divergence_add (D.riemannian p.1 hp).toSmoothMetric
    (V := onSlice X p.1) (W := onSlice Y p.1) hX hY
  rw [div4,div4,div4,sliceDiv_eq hp,sliceDiv_eq hp,sliceDiv_eq hp,map_add]
  refine (congrArg (· + _) h).trans ?_
  exact add_add_add_comm _ _ _ _

theorem div4_const (c : ℝ) : div4 D (fun q => c • X q) p = c * div4 D X p := by
  have h := div4_smul (D := D) hp hX (f := fun _ => c) mdifferentiableAt_const
  rw [h,mvfderiv_const]
  exact add_zero _

omit hp [FiniteDimensional ℝ E] in
theorem SliceDiff.const (c : ℝ) : SliceDiff (fun q => c • X q) p :=
  MDifferentiableAt.smul_section (E := fun x : M => TangentSpace 𝓢 x)
    (s := onSlice X p.1) (f := fun _ : M => c) mdifferentiableAt_const hX

include hY in
/-- The extension is linear over `ℂ`. The field `(c+id)(X+iY)` has the parts `cX-dY`, `cY+dX`. -/
theorem complexDiv4_smul (c : ℂ) :
    complexDiv4 D (fun q => c.re • X q + (-c.im) • Y q) (fun q => c.re • Y q + c.im • X q) p =
      c * complexDiv4 D X Y p := by
  rw [complexDiv4,complexDiv4,div4_add hp (hX.const _) (hY.const _),
    div4_add hp (hY.const _) (hX.const _),div4_const hp hX,div4_const hp hX,div4_const hp hY,
    div4_const hp hY]
  apply Complex.ext
  · simp [Coarea.complexPart]
    ring
  · simp [Coarea.complexPart]

end Divergence

/-! ### The claims of the definition -/

section Claims

variable (P : PositivePhase D G O) {p : ℝ × M} {θ θ' : A}

theorem projN_zero (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O) [IsManifold 𝓘(ℝ,E) ∞ M]
    [IsManifold 𝓘(ℝ,G) ∞ A] (v : E) : projN P p θ (projN P p θ v) = projN P p θ v :=
  projN_eq P (projN_normal P hp hθ v)

/-- On `{h>0}` one has `-1<s<1`, so `q ≠ 0`. -/
theorem domain_range (h : 0 < sinSq P p θ θ') :
    -1 < s P p θ θ' ∧ s P p θ θ' < 1 ∧ q P p θ θ' ≠ 0 := by
  have hs : s P p θ θ' ^ 2 < 1 := by
    rw [sinSq] at h
    linarith
  have h₁ := abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp hs)
  exact ⟨h₁.1,h₁.2,(sub_neg.mpr h₁.2).ne⟩

/-- The pairing of smooth vector fields is smooth up to the included time faces. -/
theorem smooth_pairing {Y W : ℝ × M → ℝ × E} (hY : SmoothVector J Y) (hW : SmoothVector J W) :
    SmoothFunction J E fun p => D.metric p (Y p) (W p) := fun χ hχ => by
  refine (((smooth_metricIn (D := D) hχ).clm_apply (hY χ hχ)).clm_apply
    (hW χ hχ)).congr fun y hy => ?_
  have hx : χ.symm y.2 ∈ χ.source := χ.map_target hy.2.2
  have hq : coords χ (y.1,χ.symm y.2) = y := Prod.ext rfl (χ.right_inv hy.2.2)
  have h := D.metricIn_frame hχ (p := (y.1,χ.symm y.2)) hx (Y (y.1,χ.symm y.2))
    (W (y.1,χ.symm y.2))
  rw [hq] at h
  exact h.symm

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A]

theorem smooth_normal (hθ : θ ∈ O) : SmoothVector J fun q => ((0:ℝ),PhaseSlab.normal P q θ) :=
  (PositivePhase.comp_N (P := P) (chart_mem_maximalAtlas θ)
    (PositivePhase.preferred_angle hθ)).regular (PositivePhase.preferred_angle hθ)

/-- The set `{h>0}` is relatively open in the slab. -/
theorem domain_open (hθ : θ ∈ O) (hθ' : θ' ∈ O) :
    ∃ W : Set (ℝ × M), IsOpen W ∧ domain P θ θ' = space J M ∩ W := by
  have hs : ContinuousOn (fun p => s P p θ θ') (space J M) := by
    refine (smooth_continuousOn (smooth_pairing (D := D) (smooth_normal P hθ)
      (smooth_normal P hθ'))).congr fun p _ => ?_
    change _ = D.metric p (0,PhaseSlab.normal P p θ) (0,PhaseSlab.normal P p θ')
    rw [metric_slice]
    simp [s]
  have hc : ContinuousOn (fun p => sinSq P p θ θ') (space J M) :=
    continuousOn_const.sub (hs.pow 2)
  obtain ⟨W,hW,he⟩ := continuousOn_iff'.mp hc (Ioi 0) isOpen_Ioi
  refine ⟨W,hW,?_⟩
  rw [inter_comm,← he]
  exact Set.ext fun p => ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩

end Claims

end Curvature.Optical.Canonical
