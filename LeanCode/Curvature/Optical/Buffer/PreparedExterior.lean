import Curvature.Optical.Buffer.PreparedSeed

/-!
# The exterior record of a prepared buffer

For `st:fm093-2:prepared-buffer` (4). The Cartesian fields of a prepared buffer form a normal prefix
in the sense of `st:fm094-1:prefix-input` with starting radius eight, and its increasing phase is an
input of `st:a16-exterior:phase` at affine radius `3/2`. Hence the estimates of that proposition
hold on the same slab, both caps included, at every dyadic radius from `R_ext` on.
-/

open Set MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Exterior (radius)
open Parabolic.Graph (gradientLength)
open PhaseSlab (sliceVolume)

namespace BufferSlab

variable {S Λ η : ℝ} {B : BufferSlab S Λ} {q : Exterior.Parameters} {e : ℕ → ℝ}

/-- The estimates of field (4) on the Cartesian fields of a buffer slab give the normal prefix. -/
theorem ExteriorBounds.normal_prefix (h : B.ExteriorBounds q η e) (hη : η ∈ Icc (0:ℝ) 1)
    (hΛ : q.Λ = Λ) (hj : radius q.jIn = 8) : Exterior.Prefix q η (B.fields e) := by
  subst hΛ
  have hn (t : ℝ) : (B.fields e).lapse t = fun x => B.slab.n (t,x) :=
    funext fun x => B.fields_lapse e t x
  have hd {t : ℝ} (ht : t ∈ Icc 0 S) : (B.fields e).dt t = fun x => B.dn (t,x) :=
    funext fun x => B.fields_dt e ht x
  have hr {t : ℝ} (ht : t ∈ Icc 0 S) :
      (B.fields e).normalLapse t = fun x => B.slab.rate (t,x) B.slab.n :=
    funext fun x => B.fields_normalLapse e ht x
  have hg {t : ℝ} (ht : t ∈ Icc 0 S) (f : ℝ × Space → ℝ) :
      gradientLength ((B.fields e).spatial t) (fun x => f (t,x)) =
        fun x => B.slab.length (t,x) (B.slab.grad (t,x) f) :=
    funext fun x => B.fields_gradient e ht f x
  have he : ∀ t ∈ Icc 0 S, (B.fields e).energy t +
      eLpNorm (gradientLength ((B.fields e).spatial t) ((B.fields e).normalLapse t)) 2
        ((B.fields e).μ t) ≤ ENNReal.ofReal (q.K*η) := fun t ht => by
    rw [B.fields_volume e ht,hr ht,hg ht fun z => B.slab.rate z B.slab.n]
    exact h.energy t ht
  refine ⟨⟨hη,B.S_le,B.fields_geometry e,fun t ht x => B.fields_maximal e ht x,B.fields_bounds e,
    B.fields_range e,fun t ht => ?_,fun t ht => ?_,fun t ht => le_self_add.trans (he t ht),
    fun t ht => ?_,fun t ht => ?_,h.nonneg,h.square,h.slow,fun j hr m => h.initial j (hj ▸ hr) m⟩,
    hj,fun t ht => ?_,fun t ht => ?_,he⟩
  · rw [B.fields_volume e ht,hn]
    exact h.six t ht
  · rw [B.fields_volume e ht,hn,hg ht B.slab.n]
    exact h.grad t ht
  · rw [B.fields_volume e ht,hn]
    exact h.deviation t ht
  · rw [B.fields_volume e ht,show (B.fields e).logLength t = _ from
      funext fun x => B.fields_logLength e ht x]
    exact h.log t ht
  · rw [B.fields_volume e ht,hd ht]
    exact h.dsix t ht
  · rw [B.fields_volume e ht,hd ht,hg ht B.dn]
    exact h.dgrad t ht

end BufferSlab

namespace PreparedBuffer

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : Preparation p} {S h η I₀ : ℝ}
    (D : PreparedBuffer P S h η I₀)

/-- The normal prefix record of a prepared buffer, with starting radius eight. -/
theorem normal_prefix : Exterior.Prefix P.par η (D.fields D.e) :=
  D.exterior.normal_prefix D.η_mem rfl P.inner

/-- The increasing phase is smooth up to the caps with nonzero momentum, satisfies
`∂_tu₋ = n√(pᵀg⁻¹p)` and is affine for `|x| > 3/2` at time zero. -/
theorem phaseInput : Exterior.PhaseInput (D.fields D.e) (3/2) D.u :=
  D.phase_input D.e (by norm_num) fun _ hx θ => D.seed_affine hx.le θ

/-- The conclusions of the exterior phase proposition at every dyadic radius `R ≥ R_ext`, with the
constants fixed before the slab. -/
theorem phase_conclusion (j : ℕ) (hj : P.Rext ≤ radius j) :
    (∀ m : ℕ, 1 ≤ m → Exterior.Phase.Pointwise D.normal_prefix.input D.phaseInput j m (P.C m)) ∧
      Exterior.Phase.Additional D.normal_prefix.input D.phaseInput j (P.C 6) :=
  P.phase D.normal_prefix D.η_le D.phaseInput j hj

/-- The coefficient bounds at every dyadic radius `R ≥ R_b`, with the constants fixed before the
slab. -/
theorem coefficient_bounds (j m : ℕ) (hj : radius P.jb ≤ radius j) :
    Exterior.Coefficients.Bounds (D.fields D.e) η j m (Exterior.annulus (radius j)) (P.coef m) ∧
      (m ≤ 1 → Exterior.Coefficients.CurvatureBound (D.fields D.e) j m
        (Exterior.annulus (radius j))
        (P.coef m)) :=
  P.coefficients.annular D.normal_prefix (D.η_le.trans P.small.2) hj m

end PreparedBuffer
end Curvature.Optical.Buffer
