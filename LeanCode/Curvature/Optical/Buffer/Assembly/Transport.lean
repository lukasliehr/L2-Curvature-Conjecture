import Curvature.Optical.Buffer.Angular.Reflect
import Curvature.Optical.Buffer.Assembly.ZeroCap

/-!
# Signs, labels and the transported cutoff of the moving section record

`st:a19-angular-heat:setting`. On the increasing branch `u = u₋` the signed phase of the ordinary
estimates is `U = -u₋`, with `TU = -|∇U| < 0` and `b∇U = N`. The graph labels and the optical labels
of a level describe the same section. The phase and its angular derivative are constant along L, so
`nL = ∂_t` at fixed optical labels. The prepared buffer is an input of the buffer proposition at
`A = 2` and `C_𝒜 = 2√2`, which gives the transported cutoff. The radial companion of `ι` is a
different function and has no transport property.
-/

open MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry.NormalSlab (diff)
open Bootstrap (Branch)
open InitialCap (seedAngle seedAngle_minus)
open NormalData (Sign minus plus Ψ)
open NormalizedPhase (AngularBasis)
open Sharp (X)

/-- The phase and its angular derivative are constant along the null generator. -/
theorem BufferSlab.Charts.optical_constant {S Λ A : ℝ} {B : BufferSlab S Λ} (h : B.Charts A)
    (θ : Sphere) {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) :
    diff (Time.Domain.closedInterval B.pos) (fun q : ℝ × Space => Ψ B.u q.1 θ q.2) q
      (B.phase.L q θ) = 0 := by
  obtain ⟨t,x⟩ := q
  have ht : t ∈ Icc 0 S := hq
  have hn : B.slab.n (t,x) ≠ 0 := (B.slab.positive t ht x).ne'
  obtain ⟨-,-,h₁,h₂,h₃⟩ := h.optical_rays θ
  have h₄ := h₃ t ht (Ψ B.u t θ x)
  rw [h₁ t ht x] at h₄
  have h₅ : HasFDerivWithinAt (fun q : ℝ × Space => Ψ B.u q.1 θ q.2)
      (diff (Time.Domain.closedInterval B.pos) (fun q : ℝ × Space => Ψ B.u q.1 θ q.2) (t,x))
      (Icc 0 S ×ˢ univ) (t,B.X θ (t,Ψ B.u t θ x)) := by
    rw [h₁ t ht x]
    exact ((h.optical_contDiffOn θ (t,x) ⟨ht,mem_univ _⟩).differentiableWithinAt
      (by simp)).hasFDerivWithinAt
  have h₆ := HasFDerivWithinAt.comp_hasDerivWithinAt
    (f := fun s => (s,B.X θ (s,Ψ B.u t θ x))) t h₅ h₄ fun s hs => ⟨hs,mem_univ _⟩
  have h₇ := (uniqueDiffOn_Icc B.pos t ht).eq_deriv _ h₆
    ((hasDerivWithinAt_const t (Icc 0 S) (Ψ B.u t θ x)).congr
      (fun s hs => h₂ s hs _) (h₂ t ht _))
  rw [map_smul] at h₇
  exact (smul_eq_zero.mp h₇).resolve_left hn

namespace FaceRecord

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
  {p : Initial.Annulus.Parameters A} {P : FaceChoices p} {S h η : ℝ} (D : FaceRecord P S h η)

include D in
/-- The two smallness conditions of the broad record, with the provisional lapse threshold
`ε_Λ/(4+3((4/√3)Λ^{3/2})^{3/2})` and the ordinary threshold at `(K_o,Λ)`. -/
theorem thresholds : η ≤ Lapse.provisionalThreshold P.par.Λ ∧
    h + √η ≤ FixedFace.ordinaryThreshold P.Ko P.par.Λ :=
  ⟨D.broad.lapseSmall,D.broad.ordinarySmall⟩

/-- At every angle `U = -u₋` satisfies `TU = -|∇U| < 0`, and its null lapse and its normal `b∇U` are
`b = |∇u₋|⁻¹` and `N = -b∇u₋`. -/
theorem signs {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) (θ : Sphere) :
    D.broad.U minus (t,x,θ) = -D.buffer.u (t,x,θ) ∧
    (D.broad.P.TU (D.broad.U minus) (t,x) θ =
      -D.broad.P.length (t,x) (D.broad.P.grad (D.broad.U minus) (t,x) θ) ∧
        D.broad.P.TU (D.broad.U minus) (t,x) θ < 0) ∧
    D.broad.P.b (D.broad.U minus) (t,x) θ = D.buffer.b (t,x) θ ∧
    D.broad.P.V (D.broad.U minus) (t,x) θ = D.buffer.N (t,x) θ ∧
    D.buffer.b (t,x) θ = (D.buffer.slab.length (t,x) (D.buffer.phase.gradU (t,x) θ))⁻¹ ∧
    D.buffer.N (t,x) θ = -(D.buffer.b (t,x) θ • D.buffer.phase.gradU (t,x) θ) := by
  have hq : ((t,x) : ℝ × Space) ∈ Lapse.slab S := ⟨ht,mem_univ x⟩
  have H := D.same
  refine ⟨?_,⟨(D.broad.phase minus).equation (t,x) hq θ,
    (D.broad.phase minus).negative (t,x) hq θ⟩,?_,?_,?_,rfl⟩
  · change minus.val * D.broad.u minus (t,x,θ) = _
    rw [(D.phases t ht x θ).1]
    exact neg_one_mul _
  · exact (FixedFace.increasing_b (D.broad.phase minus) θ hq).symm.trans
      (H.b (p := (t,x)) ht θ)
  · exact congrArg Prod.snd ((FixedFace.increasing_N (D.broad.phase minus) θ hq).symm.trans
      (H.N (p := (t,x)) ht θ))
  · exact congrArg (·⁻¹) (D.buffer.phase.equation (t,x) ht θ (mem_univ θ))

/-- `L = T+N` and `B = T-N`, and at every angle the screen projection of a spatial vector is
`Y - g(Y,N)N`. Hence fixed spatial arguments give the same angular variations of a spacetime form
and of its spatial restriction. -/
theorem projections (q : ℝ × Space) (θ : Sphere) :
    D.buffer.phase.L q θ = D.buffer.slab.T q + ((0:ℝ),D.buffer.N q θ) ∧
    D.buffer.phase.B q θ = D.buffer.slab.T q - ((0:ℝ),D.buffer.N q θ) ∧
    ∀ Y : Space, D.buffer.phase.proj q θ ((0:ℝ),Y) =
      ((0:ℝ),Y - D.buffer.slab.slice q Y (D.buffer.N q θ) • D.buffer.N q θ) :=
  ⟨rfl,rfl,fun Y => PhaseSlab.proj_slice D.buffer.phase Y⟩

/-- `L(u₋) = 0` and `L(d_ωu₋[e]) = 0`. -/
theorem transport (θ : Sphere) {q : ℝ × Space} (hq : q.1 ∈ Icc 0 S) :
    diff (Time.Domain.closedInterval D.buffer.pos) (fun q : ℝ × Space => D.buffer.u (q.1,q.2,θ)) q
      (D.buffer.phase.L q θ) = 0 ∧
    ∀ e : planeAt θ, diff (Time.Domain.closedInterval D.buffer.pos)
      (fun q : ℝ × Space => (Ψ D.buffer.u q.1 θ q.2).snd e) q (D.buffer.phase.L q θ) = 0 := by
  have H := D.buffer.charts.optical_constant θ hq
  have hd : DifferentiableWithinAt ℝ (fun q : ℝ × Space => Ψ D.buffer.u q.1 θ q.2)
      (Icc 0 S ×ˢ univ) q :=
    (D.buffer.charts.optical_contDiffOn θ q ⟨hq,mem_univ _⟩).differentiableWithinAt (by simp)
  have hu : UniqueDiffWithinAt ℝ (Icc 0 S ×ˢ (univ : Set Space)) q :=
    ((uniqueDiffOn_Icc D.time.1).prod uniqueDiffOn_univ) q ⟨hq,mem_univ _⟩
  refine ⟨PhaseSlab.du_L D.buffer.phase hq (mem_univ θ),fun e => ?_⟩
  let ℓ : PhaseSpace θ →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ e).comp
    ((ContinuousLinearMap.snd ℝ ℝ (planeAt θ →L[ℝ] ℝ)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (planeAt θ →L[ℝ] ℝ)).toContinuousLinearMap)
  have h₁ := (HasFDerivAt.comp_hasFDerivWithinAt (f := fun q : ℝ × Space => Ψ D.buffer.u q.1 θ q.2)
    q (ℓ.hasFDerivAt (x := Ψ D.buffer.u q.1 θ q.2)) hd.hasFDerivWithinAt).fderivWithin hu
  exact (congrArg (fun α : ℝ × Space →L[ℝ] ℝ => α (D.buffer.phase.L q θ)) h₁).trans
    ((congrArg ℓ H).trans (map_zero ℓ))

/-- The optical chart of a level v with a round basis of `ω^⊥`. The labels are `y = d_ωu₋`, the
chart is a diffeomorphism onto the face and its time vector is `nL`. -/
theorem optical_chart (f : Face) :
    let B := D.buffer.toBufferSlab
    ContDiffOn ℝ ∞ (f.chart B) (Icc 0 S ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun p => (p.1,f.labels B p)) (Icc 0 S ×ˢ univ) ∧
    MapsTo (f.chart B) (Icc 0 S ×ˢ univ) (f.sheet B) ∧
    (∀ z ∈ Icc 0 S ×ˢ (univ : Set X), ((f.chart B z).1,f.labels B (f.chart B z)) = z) ∧
    (∀ p ∈ f.sheet B, f.chart B (p.1,f.labels B p) = p) ∧
    ∀ t ∈ Icc 0 S, ∀ y, HasDerivWithinAt (fun s => f.chart B (s,y))
      (B.slab.n (f.chart B (t,y)) • B.phase.L (f.chart B (t,y)) f.θ) (Icc 0 S) t :=
  f.chart_diffeo D.buffer.charts

/-- The graph of the level z of `U_σ` and the optical chart describe the same physical section
`{u₋(t,·,ω₀) = -z}` at every time, with possibly different labels. Here `ω₀ = ω` for `U₋ = -u₋`
and `ω₀ = -ω` for `U₊ = u₊`. -/
theorem sections (σ : Sign) (w : Sphere) (z : ℝ) (a : AngularBasis (seedAngle σ w)) {t : ℝ}
    (ht : t ∈ Icc 0 S) :
    range (fun y : X => (D.graph.branch σ w).x (t,z,y)) =
        {x | D.buffer.u (t,x,seedAngle σ w) = -z} ∧
      range (fun y : X => (⟨-z,seedAngle σ w,a⟩ : Face).point D.buffer.toBufferSlab (t,y)) =
        {x | D.buffer.u (t,x,seedAngle σ w) = -z} := by
  constructor
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      have h₁ := (D.graph.branch σ w).phase t ht (z,y)
      rw [D.signed_identity σ w ht] at h₁
      exact neg_eq_iff_eq_neg.mp h₁
    · intro hx
      obtain ⟨e,he⟩ := (D.graph.branch σ w).diffeo t ht
      obtain ⟨r,hr⟩ := e.surjective x
      have h₂ : (D.graph.branch σ w).x (t,r) = x := (congrFun he r).symm.trans hr
      have h₃ := (D.graph.branch σ w).phase t ht r
      rw [h₂,D.signed_identity σ w ht,show D.buffer.u (t,x,seedAngle σ w) = -z from hx,neg_neg]
        at h₃
      exact ⟨r.2,by rw [h₃]; exact h₂⟩
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact Face.point_mem _ D.buffer.charts ht y
    · exact fun hx => ⟨_,Face.point_labels (⟨-z,seedAngle σ w,a⟩ : Face) D.buffer.charts ht hx⟩

/-- The faces of the broad record at the sign of `u₋` have the same sections. The level z of
`U = -u₋` is the level `-z` of `u₋`. -/
theorem broad_section (θ : Sphere) (z : ℝ) (a : AngularBasis θ) {t : ℝ} (ht : t ∈ Icc 0 S) :
    range (fun y : X => (D.broad.chart minus a).Φ t (z,y)) = {x | D.buffer.u (t,x,θ) = -z} := by
  have h (x : Space) : (D.broad.chart minus a).U (t,x) = -D.buffer.u (t,x,θ) := (D.signs ht x θ).1
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact neg_eq_iff_eq_neg.mp ((h _).symm.trans ((D.broad.chart minus a).level t ht (z,y)))
  · intro hx
    obtain ⟨r,hr⟩ := ((D.broad.chart minus a).Φ t).surjective x
    have h₁ := (D.broad.chart minus a).level t ht r
    change (D.broad.chart minus a).Φ t r = x at hr
    rw [hr,h,show D.buffer.u (t,x,θ) = -z from hx,neg_neg] at h₁
    exact ⟨r.2,by rw [h₁]; exact hr⟩

/-- The transported cutoff of the buffer proposition at `A = 2` and `C_𝒜 = 2√2`, with the radius
`ρ₀ = a_opt(r₂+√Λ)`. It has values in `[0,1]`, is smooth up to the caps, satisfies `nLϑ_ω = 0` and
is one on `K₂ = [0,S] × B_{r₂}`. The companion `ϑ(x) = φ(|x|/R_*-3)` belongs to the choices. -/
theorem cutoffs (θ : Sphere) :
    let Q := D.buffer.input
    let r₂ := P.angularChoices.supportRadius
    let ρ₀ := P.angularChoices.labelRadius
    (∀ q : ℝ × Space, Q.rayCut θ q =
      profile (‖Ψ D.buffer.u q.1 θ q.2 - Ψ D.buffer.u 0 θ 0‖^2/ρ₀^2)) ∧
    (∀ q, Q.rayCut θ q ∈ Icc (0:ℝ) 1) ∧ Slab.Smooth (Icc 0 S) (Q.rayCut θ) ∧
    (∀ q : ℝ × Space, q.1 ∈ Icc 0 S → diff (Time.Domain.closedInterval D.buffer.pos) (Q.rayCut θ) q
      (D.buffer.slab.n q • D.buffer.phase.L q θ) = 0) ∧
    (∀ q ∈ Icc 0 S ×ˢ closedBall (0:Space) r₂, Q.rayCut θ q = 1) ∧
    (tsupport fun x => Q.rayCut θ (0,x)) ⊆ closedBall 0 (2*P.angularChoices.opticalRatio*ρ₀) ∧
    2*P.angularChoices.opticalRatio*ρ₀ < P.angularChoices.capRadius ∧
    ∀ x, P.ϑ x = P.step.φ (‖x‖/P.R - 3) := by
  intro Q r₂ ρ₀
  have hr : r₂ = radiusTwo 2 P.par.Λ P.R := by
    change 2*√P.par.Λ*(3*(2*√P.par.Λ)*P.R+1)+3 = 2*√P.par.Λ*(2*√P.par.Λ*(3*P.R)+1)+1+2
    ring
  have hρ : ρ₀ = BufferSlab.cutRadius 2 P.par.Λ (radiusTwo 2 P.par.Λ P.R) := by
    rw [← hr]
    rfl
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Q.rayCut_spec θ
  refine ⟨fun q => ?_,h₁,h₂,h₃,fun q hq => h₄ q (by rwa [← hr]),(Q.rayCut_support θ hρ).2.1,
    lt_add_one _,fun _ => rfl⟩
  rw [hρ]
  rfl

end FaceRecord
end Curvature.Optical.Buffer
