import Curvature.Dispersive.Phase.Null

/-!
# Rays of a phase family

Definition `st:dispersive:ray-def` and Lemma `st:fd151-1:angular-trace`. On an interval with (D5)
the ray from `x ∈ Σ_t` in the direction `ω` has the value `Φ_{τ,ω}⁻¹(Φ_{t,ω}(x))` in the slice at
each time `τ`. The inverse is defined on the whole target, so there are no further conditions. The
angular derivative at a fixed direction is a smooth function on the slab, the boundary included.
-/

open Set Module Manifold
open scoped Manifold Topology ContDiff
noncomputable section

namespace Curvature.Dispersive.Rays

open Angular (Sphere Space planeAt)

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {u : M × Sphere → ℝ}

/-- An interval of times of the slab on which (D5) holds. It can be a single time. -/
structure Interval (h : PhaseFamily (V := V) I g J t P j o u) (K : Set ℝ) : Prop where
  connected : K.OrdConnected
  subset : K ⊆ J.carrier
  charts : h.D5 K

namespace Interval

variable {h : PhaseFamily (V := V) I g J t P j o u} {K : Set ℝ} (R : Interval h K)

/-- A time of the interval as a time of the slab. -/
def time (τ : K) : J := ⟨τ.val,R.subset τ.property⟩

/-- The optical map at a time of the interval as a diffeomorphism onto the entire target. -/
def optical (τ : K) (θ : Sphere) : P (R.time τ) ≃ₘ^∞⟮𝓘(ℝ,V),𝓘(ℝ,Target θ)⟯ Target θ :=
  (R.charts (R.time τ) τ.property θ).choose

theorem optical_eq (τ : K) (θ : Sphere) : ⇑(R.optical τ θ) = h.Φ (R.time τ) θ :=
  (R.charts (R.time τ) τ.property θ).choose_spec

variable (a : K) (x : P (R.time a)) (θ : Sphere) (τ : K)

/-- The ray through `x`, a dependent function of the time with values in the slices. -/
def ζ (τ : K) : P (R.time τ) := (R.optical τ θ).symm (h.Φ (R.time a) θ x)

/-- The ambient curve of the ray. -/
def γ (τ : K) : M := j (R.time τ) (R.ζ a x θ τ)

theorem Φ_injective : Function.Injective (h.Φ (R.time τ) θ) :=
  R.optical_eq τ θ ▸ (R.optical τ θ).injective

/-- The optical map is constant along the ray. -/
theorem Φ_ζ : h.Φ (R.time τ) θ (R.ζ a x θ τ) = h.Φ (R.time a) θ x := by
  rw [← R.optical_eq]
  exact (R.optical τ θ).apply_symm_apply _

/-- The slice value is the only point with the same optical value. -/
theorem ζ_unique {z : P (R.time τ)} (hz : h.Φ (R.time τ) θ z = h.Φ (R.time a) θ x) :
    z = R.ζ a x θ τ := R.Φ_injective θ τ (hz.trans (R.Φ_ζ a x θ τ).symm)

/-- The ray starts at `x`. -/
theorem ζ_start : R.ζ a x θ a = x := (R.ζ_unique a x θ a rfl).symm

theorem γ_start : R.γ a x θ a = j (R.time a) x := congrArg (j (R.time a)) (R.ζ_start a x θ)

/-- On a single time the slice value is `x` and the ambient value is its inclusion. -/
theorem ray_single (hK : K = {a.val}) :
    τ = a ∧ R.ζ a x θ a = x ∧ R.γ a x θ τ = j (R.time a) x := by
  obtain rfl : τ = a := Subtype.ext (hK ▸ τ.property : τ.val ∈ ({a.val} : Set ℝ))
  exact ⟨rfl,R.ζ_start τ x θ,R.γ_start τ x θ⟩

theorem clock_γ : t (R.γ a x θ τ) = τ.val := h.level (R.time τ) _

end Interval

/-- Lemma `st:fd151-1:angular-trace`. The angular derivative at a fixed direction is smooth on the
slab with its boundary, and the one of a difference of two phases is the difference. -/
theorem angular_trace (h : PhaseFamily (V := V) I g J t P j o u) (θ : Sphere) (v : planeAt θ) :
    SmoothScalar I (fun p => angularD (fun ν => u (p,ν)) θ v) ∧
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun p => angularD (fun ν => u (p,ν)) θ v) ∧
    ∀ p q, angularD (fun ν => u (p,ν) - u (q,ν)) θ v =
      angularD (fun ν => u (p,ν)) θ v - angularD (fun ν => u (q,ν)) θ v := by
  refine ⟨h.smooth_label θ v,Coarea.scalar_contMDiff (h.smooth_label θ v),fun p q => ?_⟩
  have hd (p) : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) (fun ν => u (p,ν)) θ :=
    (h.angle_smooth p).mdifferentiable (by simp) θ
  exact angularD_of_line ((h.angle_smooth p).sub (h.angle_smooth q) |>.mdifferentiable (by simp) θ)
    ((line_deriv (hd p) v).sub (line_deriv (hd q) v))

end Curvature.Dispersive.Rays
