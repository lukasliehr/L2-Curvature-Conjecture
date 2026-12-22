import Curvature.Optical.NormalizedPhase.SliceTransport
import Curvature.Optical.NormalizedPhase.Unique
import Curvature.Optical.RayChart.Tests
import Curvature.Optical.RayVariation.Unique

/-!
# Signed phases on a normal product

For Theorem `st:active-optical:ray-chart:quantitative`. The equations are `Tu = -σ|∇u| ≠ 0`
with the seeds `a₀(x,ω)` and `-a₀(x,-ω)`. The families `σu` are normalized phases related by the
antipodal map, so both tests pass from one sign to the other. For the product of a datum these
are the phases of Definition `st:fd031-1:normal-data` with nonvanishing differential.
-/

open Filter MeasureTheory Set Manifold
open scoped Curvature.Optical.Slab ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.NormalizedPhase

open Angular (Sphere Space planeAt)
open NormalData (Event Family Model Seed Sign Ψ signed plus minus signs slice momentum bilinear)

variable {τ m δ : ℝ} {I : Set ℝ}

/-- A solution of the signed equation with its seed and nonvanishing slice gradient. -/
structure SignedPhase (P : Product τ m I) (a : Seed) (σ : Sign) (u : Family) : Prop where
  smooth : Slab.SmoothParam Model I u
  nonzero : ∀ p ∈ P.slab, ∀ θ, 0 < P.length p (P.grad u p θ)
  equation : ∀ p ∈ P.slab, ∀ θ, P.TU u p θ = -σ.val * P.length p (P.grad u p θ)
  initial : ∀ x θ, u (0,x,θ) = signed a σ (x,θ)

/-- The normalized family `U = σu`. -/
def scaled (σ : Sign) (u : Family) : Family := fun z => σ.val * u z

theorem sign_mul (σ : Sign) : σ.val * σ.val = 1 := by
  rcases σ.property with h | h <;> rw [h] <;> norm_num

theorem scaled_plus (u : Family) : scaled plus u = u := funext fun _ => one_mul _

theorem scaled_minus (u : Family) : scaled minus u = -u := funext fun _ => neg_one_mul _

/-- The slice charts of `σu` are σ times those of u. -/
theorem Ψ_scaled (σ : Sign) (u : Family) (t : ℝ) (θ : Sphere) (x : Space) :
    Ψ (scaled σ u) t θ x = σ.val • Ψ u t θ x := by
  rcases signs σ with rfl | rfl
  · rw [scaled_plus]
    exact (one_smul ℝ _).symm
  · rw [scaled_minus]
    have he : angular (slice (-u) t) θ x = -angular (slice u t) θ x := by
      refine ContinuousLinearMap.ext fun v => ?_
      have hn : mfderiv (𝓡 2) 𝓘(ℝ,ℝ) (-fun ν => u (t,x,ν)) θ =
          -mfderiv (𝓡 2) 𝓘(ℝ,ℝ) (fun ν => u (t,x,ν)) θ := mfderiv_neg
      exact DFunLike.congr_fun hn _
    refine Eq.trans ?_ (neg_one_smul ℝ _).symm
    exact congrArg (WithLp.toLp 2) (Prod.ext rfl he)

variable {P : Product τ m I} {a : Seed} {σ : Sign} {u v : Family}

theorem scaled_grad (h : Slab.SmoothParam Model I u) {p : Event} (hp : p ∈ P.slab) (θ : Sphere) :
    P.grad (scaled σ u) p θ = σ.val • P.grad u p θ := by
  have hd : DifferentiableAt ℝ (fun x => u (p.1,x,θ)) p.2 :=
    (((NormalData.fixed_angle h θ).spatial hp.1).differentiable (by simp)) p.2
  change (P.h p).inverse (fderiv ℝ (fun x => σ.val * u (p.1,x,θ)) p.2) = _
  rw [fderiv_const_mul hd,map_smul]
  rfl

theorem length_sign (σ : Sign) (p : Event) (w : Space) : P.length p (σ.val • w) = P.length p w := by
  rw [Product.length,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,sign_mul,
    one_mul]
  rfl

namespace SignedPhase

/-- The family `σu` is a normalized phase. -/
theorem normalized (h : SignedPhase P a σ u) : Phase P (scaled σ u) := by
  have hT (p : Event) (hp : p ∈ P.slab) (θ : Sphere) :
      P.TU (scaled σ u) p θ = -P.length p (P.grad (scaled σ u) p θ) := by
    have he : P.TU (scaled σ u) p θ = σ.val * P.TU u p θ := by
      change _ * derivWithin (fun s => σ.val * u (s,p.2,θ)) I p.1 = σ.val * (_ * _)
      rw [derivWithin_const_mul_field]
      ring
    rw [he,h.equation p hp,scaled_grad h.smooth hp,length_sign,← mul_assoc,mul_neg,sign_mul,
      neg_one_mul]
  refine ⟨fun χ hχ t ht x hx => ?_,hT,fun p hp θ => ?_⟩
  · exact (h.smooth χ hχ t ht x hx).postcomp (a := fun r => σ.val * r) ⟨ht,mem_univ _⟩
      isOpen_univ (mem_univ _) (contDiff_const.mul contDiff_id).contDiffOn
  · rw [hT p hp,scaled_grad h.smooth hp,length_sign]
    exact neg_neg_of_pos (h.nonzero p hp θ)

theorem seed_plus (h : SignedPhase P a plus u) (x : Space) (θ : Sphere) :
    scaled plus u (0,x,θ) = a (x,θ) := by
  rw [scaled_plus,h.initial,NormalData.signed_plus]

theorem seed_minus (h : SignedPhase P a minus u) (x : Space) (θ : Sphere) :
    scaled minus u (0,x,θ) = a (x,-θ) := by
  rw [scaled_minus,Pi.neg_apply,h.initial,NormalData.signed_minus,neg_neg]

/-- Uniqueness of the signed solutions. -/
theorem unique (h : SignedPhase P a σ u) (h' : SignedPhase P a σ v) :
    ∀ t ∈ I, ∀ x θ, v (t,x,θ) = u (t,x,θ) := fun t ht x θ => by
  have he := uniqueness h'.normalized h.normalized
    (fun x θ => by rw [scaled,scaled,h.initial,h'.initial]) t ht x θ
  have hs := congrArg (fun r => σ.val * r) he
  simpa only [scaled,← mul_assoc,sign_mul,one_mul] using hs

/-- The normalized families are antipodal relabellings. -/
theorem antipodal (h : SignedPhase P a plus u) (h' : SignedPhase P a minus v) :
    ∀ t ∈ I, ∀ x θ, -v (t,x,θ) = u (t,x,-θ) := fun t ht x θ => by
  have he := uniqueness_antipodal h.normalized h'.normalized (a₀ := a) h.seed_plus h'.seed_minus
    t ht x θ
  rwa [scaled_plus,scaled_minus] at he

/-- If the seed charts are diffeomorphisms, then so are those of the normalized phases. -/
theorem initial_chart (h : SignedPhase P a σ u)
    (ha : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞ a) {A : ℝ} (hc : NormalData.ChartBounds a A)
    (θ : Sphere) : ∃ e : Space ≃ₘ[ℝ] PhaseSpace θ, ⇑e = Ψ (scaled σ u) 0 θ := by
  obtain ⟨e,he,-⟩ := NormalData.signed_charts ha hc σ θ
  have hs : slice u 0 = signed a σ := funext fun z => h.initial z.1 z.2
  have hu : ⇑e = Ψ u 0 θ := by rw [he,Ψ,hs]
  rcases signs σ with rfl | rfl
  · exact ⟨e,by rw [hu,scaled_plus]⟩
  · refine ⟨e.trans (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv.toDiffeomorph,
      funext fun x => ?_⟩
    rw [Ψ_scaled,← hu]
    exact (neg_one_smul ℝ _).symm

end SignedPhase

variable {w : Sign → Family} (hw : ∀ σ, SignedPhase P a σ (w σ)) {σ₀ : Sign}
include hw

/-- Two normalized phases agree up to the identity or the antipodal map of the angles. -/
theorem opposite (σ σ' : Sign) (h : σ ≠ σ') :
    ∀ θ, ∀ q ∈ P.slab, scaled σ (w σ) (q.1,q.2,-θ) = scaled σ' (w σ') (q.1,q.2,θ) := by
  have hz (t : ℝ) (ht : t ∈ I) (x : Space) (θ : Sphere) :
      scaled minus (w minus) (t,x,θ) = scaled plus (w plus) (t,x,-θ) := by
    have he := (hw plus).antipodal (hw minus) t ht x θ
    rwa [scaled_plus,scaled_minus]
  intro θ q hq
  rcases signs σ with rfl | rfl <;> rcases signs σ' with rfl | rfl
  · exact (h rfl).elim
  · exact (hz q.1 hq.1 q.2 θ).symm
  · rw [hz q.1 hq.1,neg_neg]
  · exact (h rfl).elim

/-- Both tests on one branch give them on the other branch. -/
theorem both_tests (hr : RayTest P (scaled σ₀ (w σ₀)) I δ)
    (hi : InitialTest P (scaled σ₀ (w σ₀)) δ) (σ : Sign) :
    RayTest P (scaled σ (w σ)) I δ ∧ InitialTest P (scaled σ (w σ)) δ := by
  by_cases h : σ₀ = σ
  · subst h
    exact ⟨hr,hi⟩
  have ho := opposite hw σ₀ σ h
  exact ⟨hr.transfer (.refl P) (hw σ₀).normalized (s := Neg.neg) ho Subset.rfl
    P.window.interval.measurableSet,hi.antipodal (hw σ₀).normalized P.window.start ho⟩

end Curvature.Optical.NormalizedPhase
