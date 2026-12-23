import Curvature.Dispersive.Phase.Comparison
import Curvature.Geometry.NormalLapse.Basic
import Curvature.Strichartz.Parametrix.Phase

/-!
# Fixed signed optical phase data

Definition `st:fm145-1:fixed-phase`. The slab carries a clock with values in `[t₀,t₁]`, a normal
product and a phase of sign `σ`, whose optical map `(u,d_ωu)` is on every slice and at every angle
a diffeomorphism onto `ℝ ⊕ T*_ωS²`. The cotangent plane is identified with the tangent plane by the
round metric. The number `K` bounds the null lapse, its angular derivative and the angular Gram
form of the normals. The function `σ u` is a phase family of the dispersive setting with the same
null lapse, the normal `σ N` and the generator `ℓ`, so the identities proved there apply.
-/

open Set Module Manifold IsManifold
open scoped Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Optical

open Angular (Sphere planeAt)
open Dispersive (angularD angularGradient Target targetBasis)

section Map

variable {M : Type*} {J : Time.Domain} {P : J → Type*} (j : ∀ r, P r → M) (u : M × Sphere → ℝ)

/-- The optical map `Q_{t,ω} = (u,d_ωu)` on the slice at the time `r`. -/
def opticalMap (r : J) (θ : Sphere) (z : P r) : Target θ :=
  WithLp.toLp 2 (u (j r z,θ),angularGradient (fun ν => u (j r z,ν)) θ)

/-- The function `u` and its two angular derivatives in an orthonormal basis of the angular
plane, as functions on the slab. -/
def opticalCoordinate (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) :
    Fin 3 → M → ℝ :=
  Fin.cons (fun p => u (p,θ)) fun i p => angularD (fun ν => u (p,ν)) θ (e i)

theorem opticalMap_repr (r : J) (θ : Sphere) (z : P r)
    (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (i : Fin 3) :
    (targetBasis e).repr (opticalMap j u r θ z) i = opticalCoordinate u θ e i (j r z) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Dispersive.target_zero e _
  · refine (Dispersive.target_succ e _ i).trans ?_
    rw [e.repr_apply_apply,real_inner_comm]
    exact Dispersive.angularGradient_pair _ _ _

end Map

variable {E V H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
    [TopologicalSpace N] [ChartedSpace V N]

/-- Fixed signed optical phase data over `[t₀,t₁]` with the comparison number `K`. By
`Strichartz.Phase.equation` and `Strichartz.Phase.of_equation` the condition on the phase is the
equation `Tu = -σ b⁻¹` with a nonvanishing slice gradient. -/
structure FixedPhase (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
    (g : BilinearField I M) (J : Time.Domain) (t : M → ℝ)
    (P : J → Type*) [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    (j : ∀ r, P r → M) (o : DivCurl.TimeOrientation I g) (F : ℝ × N → M) (σ : ℝ)
    (u : M × Sphere → ℝ) (t₀ t₁ K : ℝ) : Prop where
  slab : Dispersive.TimeSlab (V := V) I g J t P j o
  lt : t₀ < t₁
  short : t₁ - t₀ ≤ 1
  interval : J.carrier = Icc t₀ t₁
  lapse_mem : ∀ p, lapse I g t p ∈ Icc (1/2 : ℝ) 1
  product : NormalLapse.Product (V := V) I g J t F
  phase : Strichartz.Phase I g t σ u
  charts : ∀ r θ, ∃ e : P r ≃ₘ^∞⟮𝓘(ℝ,V),𝓘(ℝ,Target θ)⟯ Target θ, ⇑e = opticalMap j u r θ
  one_le : 1 ≤ K
  null_lapse : ∀ p θ, phase.b p θ ∈ Icc K⁻¹ K
  angular : ∀ p θ, ‖angularD (phase.b p) θ‖ ≤ K
  gram : ∀ p θ (ζ : planeAt θ),
    K⁻¹ * ‖ζ‖^2 ≤ g p (angularD (F := E) (phase.N p) θ ζ) (angularD (F := E) (phase.N p) θ ζ) ∧
      g p (angularD (F := E) (phase.N p) θ ζ) (angularD (F := E) (phase.N p) θ ζ) ≤ K * ‖ζ‖^2

namespace FixedPhase

variable {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {F : ℝ × N → M} {σ : ℝ}
    {u : M × Sphere → ℝ} {t₀ t₁ K : ℝ}
    (h : FixedPhase (V := V) I g J t P j o F σ u t₀ t₁ K)

include h

theorem pos : 0 < K := zero_lt_one.trans_le h.one_le

/-- The function `σ u` as a phase family. -/
theorem family : Dispersive.PhaseFamily (V := V) I g J t P j o (fun w => σ * u w) :=
  h.phase.family h.slab

theorem family_b (p : M) : h.family.b p = h.phase.b p :=
  funext fun θ => (h.phase.family_fields h.slab p θ).1

theorem family_N (p : M) (θ : Sphere) : h.family.N p θ = σ • h.phase.N p θ :=
  (h.phase.family_fields h.slab p θ).2.1

theorem family_L (p : M) (θ : Sphere) : h.family.L p θ = h.phase.ell p θ :=
  (h.phase.family_fields h.slab p θ).2.2

theorem N_eq (p : M) (θ : Sphere) : h.phase.N p θ = σ • h.family.N p θ := by
  rw [h.family_N,smul_smul,h.phase.sign_sq,one_smul]

/-- At a fixed point the unit normal is smooth in the angle. -/
theorem N_angle (p : M) : ContMDiff (M' := E) (𝓡 2) 𝓘(ℝ,E) ∞ (h.phase.N p) := by
  have he : (h.phase.N p : Sphere → E) = fun θ => σ • (h.family.N p θ : E) :=
    funext fun θ => h.N_eq p θ
  rw [he]
  exact (ContinuousLinearMap.contMDiff (σ • ContinuousLinearMap.id ℝ E)).comp (h.family.N_angle p)

/-- The angular derivatives of the normals. -/
theorem family_dN (p : M) (θ : Sphere) (ζ : planeAt θ) :
    h.family.dN p θ ζ = σ • angularD (F := E) (h.phase.N p) θ ζ := by
  let A : E →L[ℝ] E := σ • ContinuousLinearMap.id ℝ E
  let f : Sphere → E := h.phase.N p
  have he : (h.family.N p : Sphere → E) = A ∘ f := funext fun θ => h.family_N p θ
  have hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ,E) f θ := (h.N_angle p θ).mdifferentiableAt (by simp)
  have hc := Dispersive.angularD_comp (A := A) A.differentiableAt hf ζ
  rw [ContinuousLinearMap.fderiv] at hc
  exact (congrArg (fun q : Sphere → E => angularD q θ ζ) he).trans hc

theorem family_gram (p : M) (θ : Sphere) (ζ : planeAt θ) : h.family.Gram p θ ζ ζ =
    g p (angularD (F := E) (h.phase.N p) θ ζ) (angularD (F := E) (h.phase.N p) θ ζ) := by
  let G : E →L[ℝ] E →L[ℝ] ℝ := g p
  let x : E := angularD (F := E) (h.phase.N p) θ ζ
  have hx : (h.family.dN p θ ζ : E) = σ • x := h.family_dN p θ ζ
  change G (h.family.dN p θ ζ) (h.family.dN p θ ζ) = G x x
  rw [hx]
  simp only [map_smul,smul_apply,smul_eq_mul]
  rw [← mul_assoc,h.phase.sign_sq,one_mul]

theorem family_coordinate (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (i : Fin 3)
    (p : M) : h.family.coordinate θ e i p = σ * opticalCoordinate u θ e i p := by
  refine Fin.cases rfl (fun i => ?_) i
  have hs : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) (fun ν => u (p,ν)) θ := by
    obtain ⟨G,D,R⟩ := Dispersive.exists_rep h.phase.smooth (mem_extChartAt_source (I := I) p) θ
    exact R.angle_smooth.mdifferentiableAt (by simp)
  have hc := Dispersive.angularD_comp (A := (σ • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ))
    (ContinuousLinearMap.differentiableAt _) hs (e i)
  rw [ContinuousLinearMap.fderiv] at hc
  exact hc

theorem smooth_coordinate (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (i : Fin 3) :
    SmoothScalar I (opticalCoordinate u θ e i) := by
  have he : opticalCoordinate u θ e i = fun p => σ * h.family.coordinate θ e i p :=
    funext fun p => by rw [h.family_coordinate,← mul_assoc,h.phase.sign_sq,one_mul]
  rw [he]
  exact (SmoothScalar.constant σ).mul (h.family.smooth_coordinate θ e i)

theorem coordinate_deriv (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (i : Fin 3)
    (p : M) : mvfderiv I (h.family.coordinate θ e i) p =
      σ • mvfderiv I (opticalCoordinate u θ e i) p := by
  rw [show h.family.coordinate θ e i = fun p => σ * opticalCoordinate u θ e i p from
    funext (h.family_coordinate θ e i)]
  exact Coarea.mvfderiv_scale σ ((h.smooth_coordinate θ e i).mdifferentiable p)

/-- On spatial vectors the metric is comparable, with the constant `9K⁶`, with the sum of the
squares of the derivatives of the optical coordinates. -/
theorem comparison (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) {p : M}
    {x : TangentSpace I p} (hx : mvfderiv I t p x = 0) :
    ∑ i, mvfderiv I (opticalCoordinate u θ e i) p x^2 ≤ 9*K^6 * g p x x ∧
      g p x x ≤ 9*K^6 * ∑ i, mvfderiv I (opticalCoordinate u θ e i) p x^2 := by
  have hb : h.family.b p θ ∈ Icc K⁻¹ K := by
    rw [h.family_b]
    exact h.null_lapse p θ
  have hd : ‖h.family.db p θ‖ ≤ K := by
    rw [Dispersive.PhaseFamily.db,h.family_b]
    exact h.angular p θ
  have hc := h.family.coordinate_comparison h.one_le hb hd (fun ζ => by
    rw [h.family_gram]
    exact h.gram p θ ζ) e hx
  have hs (i : Fin 3) : mvfderiv I (h.family.coordinate θ e i) p x^2 =
      mvfderiv I (opticalCoordinate u θ e i) p x^2 := by
    rw [h.coordinate_deriv,smul_apply,smul_eq_mul,mul_pow,sq,h.phase.sign_sq,one_mul]
  simp only [hs] at hc
  exact hc

/-- The generator annihilates the optical coordinates. -/
theorem generator (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (i : Fin 3) (p : M) :
    mvfderiv I (opticalCoordinate u θ e i) p (h.phase.ell p θ) = 0 := by
  have hc : mvfderiv I (h.family.coordinate θ e i) p (h.phase.ell p θ) = 0 := by
    rw [← h.family_L]
    refine Fin.cases ?_ (fun i => ?_) i
    · exact h.family.L_u p θ
    · exact h.family.L_label p (e i)
  rw [h.coordinate_deriv,smul_apply,smul_eq_mul] at hc
  refine (mul_eq_zero.mp hc).resolve_left fun h₀ => ?_
  have hs := h.phase.sign_sq
  rw [h₀] at hs
  norm_num at hs

/-- A spatial vector which annihilates the optical coordinates vanishes. -/
theorem separated (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (p : M)
    (x : TangentSpace I p) (hx : mvfderiv I t p x = 0)
    (hu : ∀ i, mvfderiv I (opticalCoordinate u θ e i) p x = 0) : x = 0 := by
  have hc := (h.comparison θ e hx).2
  rw [Finset.sum_eq_zero fun i _ => by rw [hu i,zero_pow two_ne_zero],mul_zero] at hc
  by_contra h₀
  exact absurd (h.slab.spatial_positive hx h₀) (not_lt.mpr hc)

/-- A point is determined by its time and its optical coordinates. -/
theorem unique (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) {p q : M}
    (ht : t p = t q) (hu : ∀ i, opticalCoordinate u θ e i p = opticalCoordinate u θ e i q) :
    p = q := by
  let r : J := ⟨t q,h.slab.values q⟩
  obtain ⟨x,hx⟩ : p ∈ range (j r) := by rw [h.slab.levels]; exact ht
  obtain ⟨y,hy⟩ : q ∈ range (j r) := by rw [h.slab.levels]; rfl
  obtain ⟨f,hf⟩ := h.charts r θ
  refine hx.symm.trans ((congrArg (j r) (f.injective ?_)).trans hy)
  change f x = f y
  rw [hf]
  refine (targetBasis e).repr.injective (PiLp.ext fun i => ?_)
  rw [opticalMap_repr,opticalMap_repr,hx,hy]
  exact hu i

theorem exists_point (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) {τ : ℝ}
    (hτ : τ ∈ J.carrier) (c : Fin 3 → ℝ) :
    ∃ p, t p = τ ∧ ∀ i, opticalCoordinate u θ e i p = c i := by
  obtain ⟨f,hf⟩ := h.charts ⟨τ,hτ⟩ θ
  let y := (targetBasis e).repr.symm (WithLp.toLp 2 c)
  refine ⟨j ⟨τ,hτ⟩ (f.symm y),h.slab.level _ _,fun i => ?_⟩
  rw [← opticalMap_repr,← hf,f.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

end FixedPhase
end Curvature.Optical
