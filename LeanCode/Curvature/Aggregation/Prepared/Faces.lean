import Curvature.Aggregation.Prepared.Exterior
import Curvature.Aggregation.Prepared.Labels

/-!
# Field (2) of a prepared prefix

Definition `st:angular:faces`. For the common choices a prefix satisfies field (2) if it has the
face input at `K_f` and the exterior bounds at `K_e` and if `η ≤ η_ext`. The two estimates for the
exterior operators with the cutoff `1 - χ₀` are consequences for every exponent, for scalars and
vectors and for every compact spectral annulus. They concern one Borel integral which is zero off
the exterior chart.
-/

open Filter MeasureTheory Set Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Mixed (derivs)
open Optical.AngularGeometry
open Optical.Lapse.FixedExterior
open Optical.PhaseSlab (size)
open Sobolev (MultiIndex axis)
open TransportCap (Plane)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

/-- The exterior cutoff `q_ext = 1 - χ₀` is supported in `|x| ≥ R = 2R₁`, and its coordinate
derivatives through order four are bounded by `B_q` on the exterior chart. -/
theorem OpticalChoices.outer_spec (C : OpticalChoices p) :
    (∀ x, C.outer x = ((1 - C.χ₀ x : ℝ) : ℂ)) ∧ (∀ x, C.outer x ≠ 0 → C.R ≤ ‖x‖) ∧
      ∀ γ : MultiIndex 3, ∑ i, γ i ≤ 4 → ∀ x ∈ outside C.R₀, ‖derivs axis γ C.outer x‖ ≤ C.Bq :=
  ⟨fun _ => rfl,fun x hx => (C.exteriorCutoff.support x hx).2,
    fun γ hγ x hx => C.exteriorCutoff.bound γ hγ x hx⟩

/-- Definition `st:angular:faces`, field (2) for the common choices `C`. The face input contains
both time faces, every angle and every level. The dyadic sequence `E_D` belongs to the prefix. -/
structure FaceField (C : OpticalChoices p) {S η : ℝ} (X : SignedPrefix C.toPrefixChoices S η) :
    Prop where
  face : X.FaceInput C.Kf C.Raff
  exterior : ∃ E : ℤ → ℝ, X.ExteriorField C.Ke E
  size_le : η ≤ C.ηext

namespace FaceField

variable {C : OpticalChoices p} {S η : ℝ} {X : SignedPrefix C.toPrefixChoices S η}
    (h : FaceField C X)
include h

/-- The section area densities in the transported labels are between `K_f⁻¹` and `K_f`. -/
theorem density {t : ℝ} (ht : t ∈ Icc 0 S) (v : ℝ) (θ : Sphere) :
    let a := X.charts.chart θ
    X.area t v θ = ((volume : Measure Plane).withDensity fun y =>
      ENNReal.ofReal (a.areaDensity t (v,y))).map (fun y => a.x t (v,y)) ∧
    ∀ y, C.Kf⁻¹ ≤ a.areaDensity t (v,y) ∧ a.areaDensity t (v,y) ≤ C.Kf :=
  h.face.density ht v θ

/-- The hypotheses of the exterior lemma at `(K_e,R₀,R₁,B_q)`. -/
theorem exterior_input : ExteriorPhase X.datum.slab (normalEnd C.R₀) X.phase.u C.R₀ ∧
    (∃ E, Envelope C.R₀ (C.Ke * η) E ∧
      ExteriorBounds X.datum.slab (normalEnd C.R₀) X.phase.u C.Ke C.R₀ E) ∧
    ExteriorCutoff (normalEnd C.R₀) C.Bq C.R₁ C.outer ∧ 0 < η ∧ η ≤ min ratio C.ηext := by
  obtain ⟨E,hE⟩ := h.exterior
  exact ⟨X.exteriorEnd,⟨E,hE.envelope,hE.bounds⟩,C.exteriorCutoff,X.size.1,
    le_min (X.size.2.trans_eq (by norm_num [ratio])) h.size_le⟩

omit h in
/-- The scalar factor of the exterior operator is `(1 - χ₀)c(b - 1)^m`. -/
theorem exterior_symbol (m : ℕ) (x : ℝ × Space) (θ : Sphere) :
    scalarSymbol X.datum.slab X.phase.u C.outer m x θ =
      (((1 - C.χ₀ x.2) * X.wave x θ * (X.b x θ - 1) ^ m : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_mul]
  rfl

/-- The exterior operators for `(1 - χ₀)c(b - 1)^mN^{⊗r}` with `r ∈ {0,1}` and a Borel input on a
compact annulus. The integral converges absolutely at every point of the closed slab, is Borel and
vanishes off the exterior chart. The estimates hold in `dμ_t` at every time `t ∈ [0,S]` and in
`dV₀ = dt dμ_t`. -/
theorem exterior_estimate (m : ℕ) {r : ℕ} (hr : r ≤ 1) {s₀ s₁ : ℝ} {f : Space → ℂ}
    (d : AnnulusDatum s₀ s₁ f) :
    let U := operator X.datum.slab X.phase.u C.outer m r f
    (∀ x : ℝ × Space, x.1 ∈ Icc 0 S → Integrable (integrand (fun θ => X.phase.u (x.1,x.2,θ))
      (symbol X.datum.slab X.phase.u C.outer m r x) f)) ∧
    BorelSection X.time U ∧ (∀ x : ℝ × Space, ‖x.2‖ < C.R → U x = 0) ∧
    (∀ t ∈ Icc 0 S, eLpNorm (fun x => size X.datum.slab (t,x) (U (t,x))) 2 (X.sliceMeasure t) ≤
      ENNReal.ofReal (C.CE * η * ratio^m) * eLpNorm f 2 volume) ∧
    eLpNorm (fun x => size X.datum.slab x (U x)) 2 X.dV₀ ≤
      ENNReal.ofReal (C.CE * η * ratio^m) * eLpNorm f 2 volume := by
  obtain ⟨P,⟨E,hE,hb⟩,hq,h0,hη⟩ := h.exterior_input
  have hs := fun x hx => (hq.support x hx).1
  obtain ⟨h1,h2⟩ := C.exterior.bound X.datum.pos X.datum.le_one P h0 hη hE hb hq m hr d
  refine ⟨fun x hx => P.converges hs d m r hx,P.operator_borel hs hq.smooth.continuous d m r,
    fun x hx => operator_zero ?_,h1,h2⟩
  by_contra hn
  exact absurd (C.outer_spec.2.1 _ hn) (not_le.mpr hx)

end FaceField
end Curvature.Aggregation
