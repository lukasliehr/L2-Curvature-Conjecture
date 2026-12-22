import Curvature.AngularCutoff.Chord
import Curvature.Initial.RoundCaps
import Curvature.Optical.PhaseSlab.AngularObjects
import Curvature.TransportCap.Physical

/-!
# The derivative of the cut symbols along the generators

The identity in Lemma `st:fd139-1:weights`. Along `L` the factors of `f = χ₀ τ (b-1)^p` have the
derivatives `q = Lχ₀`, `Lτ` and `-b d`. The product rule holds up to the included times, since the
fields are smooth there. The product with a real power of `b` is a function of `b` as well, so one
computation covers `L(b^v f)` and `b^v L f`.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere ChartPlane)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.ClosedData (coords)
open Optical.Slab (side coord)

section Calculus

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {p : ℝ × M}

/-- The differential of a smooth function within the slab. -/
theorem smooth_has {f : ℝ × M → ℝ} (hf : SmoothFunction J E f) (hp : p.1 ∈ J.carrier) :
    HasFDerivWithinAt (coord (chartAt E p.2) f) (diff J f p) (side J.carrier E)
      (coords (chartAt E p.2) p) := (differentiable_preferred hf hp).hasFDerivWithinAt

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem diff_unique {f : ℝ × M → ℝ} {A : (ℝ × E) →L[ℝ] ℝ} (hp : p.1 ∈ J.carrier)
    (h : HasFDerivWithinAt (coord (chartAt E p.2) f) A (side J.carrier E)
      (coords (chartAt E p.2) p)) : diff J f p = A :=
  h.fderivWithin (side_unique J E _ ⟨hp,mem_univ _⟩)

/-- The derivative of a product of two functions and a function of a third one. -/
theorem diff_product {f g h : ℝ × M → ℝ} (hf : SmoothFunction J E f) (hg : SmoothFunction J E g)
    (hh : SmoothFunction J E h) (hp : p.1 ∈ J.carrier) {W : ℝ → ℝ} {W' : ℝ}
    (hW : HasDerivAt W W' (h p)) (X : ℝ × E) : diff J (fun q => f q * g q * W (h q)) p X =
      diff J f p X * g p * W (h p) + f p * diff J g p X * W (h p) +
        f p * g p * (W' * diff J h p X) := by
  have hx : coords (chartAt E p.2) p = (p.1,chartAt E p.2 p.2) := rfl
  have he (F : ℝ × M → ℝ) : coord (chartAt E p.2) F (coords (chartAt E p.2) p) = F p :=
    coord_apply (mem_chart_source E p.2) F
  have hW' : HasDerivAt W W' (coord (chartAt E p.2) h (coords (chartAt E p.2) p)) := by rwa [he]
  have h1 := ((smooth_has hf hp).mul (smooth_has hg hp)).mul
    (hW'.comp_hasFDerivWithinAt _ (smooth_has hh hp))
  rw [diff_unique hp (f := fun q => f q * g q * W (h q)) h1]
  simp only [add_apply,smul_apply,smul_eq_mul,Pi.mul_apply,he,Function.comp_apply]
  ring

end Calculus

section Angle

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}

/-- Jointly smooth functions are smooth on the slab at a fixed angle. -/
theorem joint_at {f : ℝ × M → A → ℝ} (hf : P.JointFunction f) {θ : A} (hθ : θ ∈ O) :
    SmoothFunction J E fun p => f p θ :=
  (hf.comp (chart_mem_maximalAtlas θ) (PositivePhase.preferred_angle hθ)).regular
    (PositivePhase.preferred_angle hθ)

end Angle

/-- A smooth function of the normal coordinates is smooth on the slab. -/
theorem spatial_smooth {J : Time.Domain} {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    SmoothFunction J Space fun p : ℝ × Space => f p.2 := fun χ hχ => by
  have h : ContDiffOn ℝ ∞ χ.symm χ.target :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_symm_of_mem_maximalAtlas hχ)
  exact hf.comp_contDiffOn (h.comp contDiffOn_snd fun z hz => hz.2.2)

namespace Transport

variable {S K Ksh : ℝ} (G : Transport S K) (m : Localizer Ksh) {p : ℝ × Space} {θ : Sphere}

/-- The derivative `q_ω = L_ω χ₀` of the cutoff. -/
def cutSlope (p : ℝ × Space) (θ : Sphere) : ℝ := G.along (fun q => m.χ₀ q.2) p θ

/-- The weight `P = b^v φ(b-1)` with `φ(x) = x^r`. -/
def weightP (v : ℝ) (r : ℕ) (p : ℝ × Space) (θ : Sphere) : ℝ := G.b p θ ^ v * (G.b p θ - 1) ^ r

/-- The weight `M = P + b^(v+1) φ'(b-1) + ϵ v P`. -/
def weightM (ϵ v : ℝ) (r : ℕ) (p : ℝ × Space) (θ : Sphere) : ℝ := G.weightP v r p θ +
  G.b p θ ^ (v + 1) * (r * (G.b p θ - 1) ^ (r - 1)) + ϵ * v * G.weightP v r p θ

variable {G}

/-- The cutoff is constant in time in the normal coordinates, so `q = dχ₀(N)`. -/
theorem cutSlope_eq (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    G.cutSlope m p θ = fderiv ℝ m.χ₀ p.2 (G.N p θ) := by
  have h : HasFDerivAt (fun q : ℝ × Space => m.χ₀ q.2)
      ((fderiv ℝ m.χ₀ p.2).comp (.snd ℝ ℝ Space)) p :=
    ((m.smooth.differentiable (by simp) p.2).hasFDerivAt).comp p hasFDerivAt_snd
  have h1 : HasFDerivWithinAt (coord (chartAt Space p.2) fun q : ℝ × Space => m.χ₀ q.2)
      ((fderiv ℝ m.χ₀ p.2).comp (.snd ℝ ℝ Space))
      (side (Time.Domain.closedInterval G.pos).carrier Space) (coords (chartAt Space p.2) p) :=
    h.hasFDerivWithinAt
  exact (congrArg (fun A : (ℝ × Space) →L[ℝ] ℝ => A (G.L p θ))
    (diff_unique (J := Time.Domain.closedInterval G.pos) (E := Space) (M := Space) (p := p)
      hp h1)).trans (congrArg (fderiv ℝ m.χ₀ p.2) (zero_add (G.N p θ)))

/-- The derivative of `χ₀ τ W(b)` along the generator. -/
theorem along_symbol (hp : p.1 ∈ Icc 0 S) (θ : Sphere) {W : ℝ → ℝ} {W' : ℝ}
    (hW : HasDerivAt W W' (G.b p θ)) :
    G.along (fun q => m.χ₀ q.2 * G.tau q θ * W (G.b q θ)) p θ =
      G.cutSlope m p θ * G.tau p θ * W (G.b p θ) + m.χ₀ p.2 * (-(G.tau p θ ^ 2 / 2) -
        G.size p (G.hat p θ) ^ 2 - G.d p θ * G.tau p θ) * W (G.b p θ) -
          m.χ₀ p.2 * G.tau p θ * (W' * (G.b p θ * G.d p θ)) := by
  have h := diff_product (J := Time.Domain.closedInterval G.pos) (E := Space) (p := p)
    (f := fun q => m.χ₀ q.2) (g := fun q => G.tau q θ) (h := fun q => G.b q θ)
    (spatial_smooth m.smooth) (joint_at (joint_tau G.phase) (mem_univ θ))
    (joint_at (P := G.phase) joint_b (mem_univ θ)) hp hW (G.L p θ)
  obtain ⟨h1,h2⟩ := G.identities hp θ
  refine h.trans ?_
  change G.cutSlope m p θ * _ * _ + _ * G.along (fun q => G.tau q θ) p θ * _ +
    _ * _ * (W' * G.along (fun q => G.b q θ) p θ) = _
  rw [h1,h2]
  ring

theorem weightP_eq (v : ℝ) (r : ℕ) (p : ℝ × Space) (θ : Sphere) :
    G.weightP v r p θ = Weights.lapse v r (G.b p θ) := rfl

theorem weightM_eq (hp : p.1 ∈ Icc 0 S) (ϵ v : ℝ) (r : ℕ) (θ : Sphere) : G.weightM ϵ v r p θ =
    Weights.volume v r (G.b p θ) + ϵ * v * Weights.lapse v r (G.b p θ) := by
  rw [weightM,weightP,Real.rpow_add (G.b_pos hp θ),Real.rpow_one,Weights.volume,Weights.lapse]
  ring

/-- The transport of the weighted symbol, `L(b^v f)`. -/
theorem weighted_identity (hp : p.1 ∈ Icc 0 S) (θ : Sphere) (v : ℝ) (r : ℕ) :
    G.along (fun q => G.b q θ ^ v * G.symbol m r q θ) p θ =
      G.cutSlope m p θ * G.weightP v r p θ * G.tau p θ - m.χ₀ p.2 * G.weightP v r p θ *
        (G.tau p θ ^ 2 / 2 + G.size p (G.hat p θ) ^ 2) -
          m.χ₀ p.2 * G.weightM 1 v r p θ * G.d p θ * G.tau p θ := by
  have hb := G.b_pos hp θ
  have h1 : HasDerivAt (fun x : ℝ => x ^ v * (x - 1) ^ r) (v * G.b p θ ^ (v - 1) *
      (G.b p θ - 1) ^ r + G.b p θ ^ v * (r * (G.b p θ - 1) ^ (r - 1) * 1)) (G.b p θ) :=
    (Real.hasDerivAt_rpow_const (.inl hb.ne')).mul
      (((hasDerivAt_id _).sub_const 1).pow r)
  have h := along_symbol (G := G) m hp θ h1
  have he : (fun q => G.b q θ ^ v * G.symbol m r q θ) = fun q =>
      m.χ₀ q.2 * G.tau q θ * (G.b q θ ^ v * (G.b q θ - 1) ^ r) := funext fun q => by
    rw [symbol]
    ring
  have h2 : G.b p θ ^ v = G.b p θ ^ (v - 1) * G.b p θ := by
    rw [← Real.rpow_add_one hb.ne',sub_add_cancel]
  rw [he,h,weightM,weightP,Real.rpow_add hb,Real.rpow_one]
  linear_combination (-m.χ₀ p.2 * G.tau p θ * v * (G.b p θ - 1) ^ r * G.d p θ) * h2.symm

/-- The weighted transport of the symbol, `b^v L f`. -/
theorem unweighted_identity (hp : p.1 ∈ Icc 0 S) (θ : Sphere) (v : ℝ) (r : ℕ) :
    G.b p θ ^ v * G.along (fun q => G.symbol m r q θ) p θ =
      G.cutSlope m p θ * G.weightP v r p θ * G.tau p θ - m.χ₀ p.2 * G.weightP v r p θ *
        (G.tau p θ ^ 2 / 2 + G.size p (G.hat p θ) ^ 2) -
          m.χ₀ p.2 * G.weightM 0 v r p θ * G.d p θ * G.tau p θ := by
  have hb := G.b_pos hp θ
  have h1 : HasDerivAt (fun x : ℝ => (x - 1) ^ r) (r * (G.b p θ - 1) ^ (r - 1) * 1) (G.b p θ) :=
    ((hasDerivAt_id _).sub_const 1).pow r
  have h := along_symbol (G := G) m hp θ h1
  change G.b p θ ^ v * G.along (fun q => m.χ₀ q.2 * G.tau q θ * (G.b q θ - 1) ^ r) p θ = _
  rw [h,weightM,weightP,Real.rpow_add hb,Real.rpow_one]
  ring

end Transport

end Curvature.TransportCap
