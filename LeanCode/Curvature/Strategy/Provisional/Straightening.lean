import Curvature.Strategy.Provisional.FlowBounds
import Curvature.Strategy.Provisional.ScreenJets.Ball

/-!
# Straightening the normalized characteristic flow

Lemma `st:fd152-3:flow`. On the annuli `A_j` with `δ_j ≤ 1/2` the exterior data obey the hypotheses
of the screen jet lemma with `a = a_j` and `A = (Σ 2^{3j}a_j²)^{1/2}`. Hence `D_x(nV)` is bounded
there, and the remaining points lie in one closed ball. The resulting bound `B` on all of `ℝ³`
bounds the differentials of the flow and of its inverse by `e^B`. The charts are the flow composed
with the initial charts, which gives the constant `D = C₀e^B`.
-/

open Filter Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Initial.Cap (ordered)
open Optical
open Optical.NormalData (Event Sign Ψ)
open Optical.NormalizedPhase (AngularBasis join label)
open ScreenJets (exists_pointBound exists_velocity_ball norm_le_axes)

variable {S Λ : ℝ} {T : TransportedDatum S}

/-! ### The spatial derivative of the velocity -/

section Exterior

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Preparation p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}

theorem ExteriorData.uniformDatum (E : ExteriorData P D hs Λ T) : UniformDatum T Λ :=
  ⟨E.one_le,E.lapse,E.comparison⟩

/-- The momenta have length between `1/2` and `3/2` where `δ_j ≤ 1/2`. -/
theorem ExteriorData.column_mem (E : ExteriorData P D hs Λ T) {j : ℕ} (hj : E.J ≤ j)
    (hδ : E.δ j ≤ 1/2) {t : ℝ} (ht : t ∈ Icc 0 S) {x : Space} (hx : x ∈ annulus j) (σ : Sign)
    (θ : Sphere) : ‖column T σ θ t x‖ ∈ Icc (1/2:ℝ) (3/2) := by
  have h₁ : ‖σ.val • θ.val‖ = 1 := by
    rw [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs]
    exact TransportedDatum.sign_abs σ
  have h₂ : ‖column T σ θ t x - σ.val • θ.val‖ ≤ 1/2 :=
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (E.zeroth j hj t ht x hx σ θ)).trans hδ
  have h₃ := abs_norm_sub_norm_le (column T σ θ t x) (σ.val • θ.val)
  rw [h₁] at h₃
  have h₄ := abs_le.mp (h₃.trans h₂)
  constructor <;> linarith [h₄.1,h₄.2]

end Exterior

/-- The spatial derivative of `X = nV` is bounded on `[0,S] × ℝ³`. The radius `2^{J₁}` depends on
`Λ` and the exterior sequences only. The bound depends in addition on the norms of `X` through order
one on the closed ball of this radius. -/
theorem exists_velocity_bound (hΛ : 1 ≤ Λ) (J : ℕ) {a δ : ℕ → ℝ}
    (ha : Summable fun j : ℕ => 2^(3*j) * a j^2) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ J₁, J ≤ J₁ ∧ ∀ M : ℝ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
        {P : Preparation p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S : ℝ}
        {T : TransportedDatum S} (E : ExteriorData P D hs Λ T), E.J = J → E.a = a → E.δ = δ →
        (∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ x ∈ Metric.closedBall (0:Space) (2^J₁),
          ‖rayVelocity T σ θ (t,x)‖ + ‖ordered 1 (fun y => rayVelocity T σ θ (t,y)) x‖ ≤ M) →
        ∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ x,
          ‖fderiv ℝ (fun y => rayVelocity T σ θ (t,y)) x‖ ≤ B := by
  obtain ⟨J₀,hJ₀⟩ := eventually_atTop.mp (hδ.eventually (eventually_le_nhds one_half_pos))
  let A₀ := √(∑' j, 2^(3*j) * a j^2)
  obtain ⟨N,hN,hb⟩ := exists_pointBound hΛ A₀
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  have hA₀ : 0 ≤ A₀ := Real.sqrt_nonneg _
  have hle (j : ℕ) : a j ≤ A₀ := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (ha.le_tsum j fun i _ => by positivity))
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ one_le_two)
  refine ⟨max J J₀,le_max_left _ _,fun M => ⟨N*A₀ + 3*|M|,by positivity,?_⟩⟩
  intro c A p P D hs S T E hJ hEa hEδ hM σ θ t ht x
  by_cases hx : ‖x‖ ≤ 2^(max J J₀)
  · have h₁ := hM σ θ t ht x (by simpa using hx)
    have h₂ (i : Fin 3) : ‖fderiv ℝ (fun y => rayVelocity T σ θ (t,y)) x (Sobolev.axis i)‖ ≤ |M| :=
      ((Initial.Cap.entry_le (l := 1) (fun y => rayVelocity T σ θ (t,y)) x fun _ => i).trans
        ((le_add_of_nonneg_left (norm_nonneg _)).trans h₁)).trans (le_abs_self M)
    refine (norm_le_axes _).trans ((Finset.sum_le_sum fun i _ => h₂ i).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_add_of_nonneg_left (by positivity)
  · have h₁ : (2:ℝ)^(max J J₀) < ‖x‖ := not_le.mp hx
    obtain ⟨j,hj₁,hj₂⟩ := exists_nat_pow_near ((one_le_pow₀ one_le_two).trans h₁.le) one_lt_two
    have hj : max J J₀ ≤ j :=
      Nat.lt_succ_iff.mp ((pow_lt_pow_iff_right₀ one_lt_two).mp (h₁.trans hj₂))
    have hx' : x ∈ annulus j := ⟨hj₁,hj₂.le⟩
    have hj' : E.J ≤ j := hJ ▸ (le_max_left _ _).trans hj
    have hd : E.δ j ≤ 1/2 := hEδ ▸ hJ₀ j ((le_max_right _ _).trans hj)
    have hh : jets T σ θ t x 2 1 + curvatureLength T t x ≤ a j := by
      have h₂ := E.higher j hj' t ht x hx' σ θ
      rw [hEa] at h₂
      linarith [jets_mono T σ θ t x (a := 2) (b := 1) (a' := 4) (b' := 3) (by norm_num)
        (by norm_num),curvatureGradient_nonneg T t x]
    have h := hb T σ θ ht x (hle j) (E.lapse t ht x) (E.comparison t ht x)
      (E.column_mem hj' hd ht hx' σ θ) hh
    refine (h.dzeroth_le ht).2.trans ((mul_le_mul_of_nonneg_left (hle j) hN₀).trans ?_)
    exact le_add_of_nonneg_right (by positivity)

/-! ### The charts -/

namespace LabelCharts

variable {h : UniformDatum T Λ}

/-- The spatial differentials of both families of charts and of their inverses are bounded by `D` in
the Euclidean product norms at the times of `I`. -/
structure Differentials (L : LabelCharts h) (I : Set ℝ) (D : ℝ) : Prop where
  graph : ∀ σ θ, ∀ t ∈ I, ∀ q w : FaceLabels, ‖fderiv ℝ (L.graph σ θ t) q w‖ ≤ D * ‖join w‖
  graph_symm : ∀ σ θ, ∀ t ∈ I, ∀ x v : Space,
    ‖join (fderiv ℝ (L.graph σ θ t).symm x v)‖ ≤ D * ‖v‖
  angular : ∀ σ θ, ∀ t ∈ I, ∀ q w : FaceLabels,
    ‖fderiv ℝ (L.angular σ θ t) q w‖ ≤ D * ‖join w‖
  angular_symm : ∀ σ θ, ∀ t ∈ I, ∀ x v : Space,
    ‖join (fderiv ℝ (L.angular σ θ t).symm x v)‖ ≤ D * ‖v‖

variable (L : LabelCharts h) (σ : Sign) (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S)
include ht

/-- The charts are `Φ_t = F_t ∘ H_0⁻¹` with the inverses `H_0 ∘ F_t⁻¹`. -/
theorem transported : (∀ q, L.graph σ θ t q = h.flow σ θ (t,L.graph σ θ 0 q)) ∧
    (∀ x, (L.graph σ θ t).symm x = (L.graph σ θ 0).symm (h.back σ θ (t,x))) ∧
    (∀ q, L.angular σ θ t q = h.flow σ θ (t,L.angular σ θ 0 q)) ∧
    ∀ x, (L.angular σ θ t).symm x = (L.angular σ θ 0).symm (h.back σ θ (t,x)) :=
  ⟨(L.graphChart σ θ).transport (h.isFlow σ θ) ht,
    fun x => by rw [L.graph_symm σ θ t ht,L.graph_symm σ θ 0 (zero_time T),h.back_zero],
    (L.angularChart σ θ).transport (h.isFlow σ θ) ht,
    fun x => by rw [L.angular_symm σ θ t ht,L.angular_symm σ θ 0 (zero_time T),
      angularLabels_back h σ _ ht]⟩

/-- The first label of both charts is `v(t,x,ω)`. The labels of the angular chart are
`(v,d_ωv)(t,x,ω)`, where the angular differential holds `(t,x)` fixed. -/
theorem labels (x : Space) : ((L.graph σ θ t).symm x).1 = T.v σ (t,x) θ ∧
    ((L.angular σ θ t).symm x).1 = T.v σ (t,x) θ ∧
    label (L.round σ θ) ((L.angular σ θ t).symm x) =
      Ψ (fun q => T.v σ (q.1,q.2.1) q.2.2) t θ x :=
  ⟨(L.graphChart σ θ).inverse_fst ht x,(L.angularChart σ θ).inverse_fst ht x,by
    rw [L.angular_symm σ θ t ht]
    exact (label (L.round σ θ)).apply_symm_apply _⟩

omit ht L in
private theorem comp_bounds {e₀ e : FaceLabels ≃ₘ[ℝ] Space} {f g : Space → Space}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (he : ∀ q, e q = f (e₀ q))
    (he' : ∀ x, e.symm x = e₀.symm (g x)) {C K : ℝ} (hC : 0 ≤ C)
    (hfK : ∀ x, ‖fderiv ℝ f x‖ ≤ K) (hgK : ∀ x, ‖fderiv ℝ g x‖ ≤ K)
    (h₀ : ∀ q w, ‖fderiv ℝ e₀ q w‖ ≤ C * ‖join w‖)
    (h₀' : ∀ x v, ‖join (fderiv ℝ e₀.symm x v)‖ ≤ C * ‖v‖) :
    (∀ q w, ‖fderiv ℝ e q w‖ ≤ C*K * ‖join w‖) ∧
      ∀ x v, ‖join (fderiv ℝ e.symm x v)‖ ≤ C*K * ‖v‖ := by
  constructor
  · intro q w
    have hd : fderiv ℝ e q w = fderiv ℝ f (e₀ q) (fderiv ℝ e₀ q w) := by
      rw [show (e : FaceLabels → Space) = f ∘ e₀ from funext he]
      exact DFunLike.congr_fun (fderiv_comp q (hf _) (e₀.contDiff.differentiable (by simp) q)) w
    rw [hd]
    refine ((fderiv ℝ f (e₀ q)).le_opNorm _).trans ?_
    calc
      _ ≤ K * (C * ‖join w‖) := mul_le_mul (hfK _) (h₀ q w) (norm_nonneg _)
        ((norm_nonneg _).trans (hfK (e₀ q)))
      _ = _ := by ring
  · intro x v
    have hd : fderiv ℝ e.symm x v = fderiv ℝ e₀.symm (g x) (fderiv ℝ g x v) := by
      rw [show (e.symm : Space → FaceLabels) = e₀.symm ∘ g from funext he']
      exact DFunLike.congr_fun
        (fderiv_comp x (e₀.symm.contDiff.differentiable (by simp) _) (hg x)) v
    rw [hd]
    refine (h₀' _ _).trans ?_
    calc
      _ ≤ C * (K * ‖v‖) := mul_le_mul_of_nonneg_left
        (((fderiv ℝ g x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hgK x) (norm_nonneg v))) hC
      _ = _ := by ring

omit σ θ ht in
/-- Bounds `C₀` of the cap charts and `B` of `D_xX` give the bound `C₀e^B` on the whole interval. -/
theorem differentials {C₀ B : ℝ} (hC : 0 ≤ C₀) (H : L.Differentials {0} C₀)
    (hB : ∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ x,
      ‖fderiv ℝ (fun y => rayVelocity T σ θ (t,y)) x‖ ≤ B) :
    L.Differentials (Icc 0 S) (C₀ * Real.exp B) := by
  have hF (σ : Sign) (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S) :
      Differentiable ℝ fun y => h.flow σ θ (t,y) :=
    ((h.isFlow σ θ).smooth.spatial ht).differentiable (by simp)
  have hG (σ : Sign) (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S) :
      Differentiable ℝ fun y => h.back σ θ (t,y) :=
    ((h.isFlow σ θ).inverse_smooth.spatial ht).differentiable (by simp)
  have k₁ (σ : Sign) (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S) :=
    comp_bounds (hF σ θ ht) (hG σ θ ht) (L.transported σ θ ht).1 (L.transported σ θ ht).2.1 hC
      (fun x => (h.flow_differential (hB σ θ) ht x).1)
      (fun x => (h.flow_differential (hB σ θ) ht x).2) (H.graph σ θ 0 rfl) (H.graph_symm σ θ 0 rfl)
  have k₂ (σ : Sign) (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S) :=
    comp_bounds (hF σ θ ht) (hG σ θ ht) (L.transported σ θ ht).2.2.1
      (L.transported σ θ ht).2.2.2 hC (fun x => (h.flow_differential (hB σ θ) ht x).1)
      (fun x => (h.flow_differential (hB σ θ) ht x).2) (H.angular σ θ 0 rfl)
      (H.angular_symm σ θ 0 rfl)
  exact ⟨fun σ θ t ht => (k₁ σ θ ht).1,fun σ θ t ht => (k₁ σ θ ht).2,
    fun σ θ t ht => (k₂ σ θ ht).1,fun σ θ t ht => (k₂ σ θ ht).2⟩

end LabelCharts

/-- Straightening of the flow of `X = nV`. The radius `2^{J₁}` is chosen from `Λ` and the exterior
sequences. The bounds `K` of `D_xF_t` and `D` of the charts depend in addition on `C₀` and a bound
`M` of the norms of `X` through order one on the closed ball of this radius, and on nothing else of
the datum. Such an `M` exists for every datum by `exists_velocity_ball`. The flow `F` with its
inverse `G` exists on all of `[0,S]`, it is smooth with its inverse up to both caps and unique. Cap
charts given by diffeomorphisms with differentials bounded by `C₀` in both directions are
transported to charts at all times. These are smooth with their inverses in time, labels and
position up to both caps. -/
theorem straightened_flow (hΛ : 1 ≤ Λ) (J : ℕ) {a δ : ℕ → ℝ}
    (ha : Summable fun j : ℕ => 2^(3*j) * a j^2) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ J₁, J ≤ J₁ ∧ ∀ M C₀ : ℝ, 1 ≤ C₀ → ∃ K D : ℝ, 1 ≤ K ∧ 1 ≤ D ∧
      ∀ {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
        {P : Preparation p} {Q : CutoffInput p} {hs : Q.d.η.toReal ≤ P.threshold} {S : ℝ}
        {T : TransportedDatum S} (E : ExteriorData P Q hs Λ T), E.J = J → E.a = a → E.δ = δ →
        (∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ x ∈ Metric.closedBall (0:Space) (2^J₁),
          ‖rayVelocity T σ θ (t,x)‖ + ‖ordered 1 (fun y => rayVelocity T σ θ (t,y)) x‖ ≤ M) →
        (∀ (σ : Sign) (θ : Sphere), ∃ F G : Event → Space,
          PrefixFlow (Icc 0 S) (rayVelocity T σ θ) F G ∧ ∀ t ∈ Icc 0 S, ∀ x,
            ‖F (t,x) - x‖ ≤ √Λ * t ∧ ‖fderiv ℝ (fun y => F (t,y)) x‖ ≤ K ∧
              ‖fderiv ℝ (fun y => G (t,y)) x‖ ≤ K) ∧
        ∀ (plane round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ)
          (g f : Sign → Sphere → FaceLabels ≃ₘ[ℝ] Space),
          (∀ σ θ x, (g σ θ).symm x = graphLabels T σ (plane σ θ) x) →
          (∀ σ θ x, (f σ θ).symm x = angularLabels T σ (round σ θ) (0,x)) →
          (∀ σ θ q w, ‖fderiv ℝ (g σ θ) q w‖ ≤ C₀ * ‖join w‖ ∧
            ‖fderiv ℝ (f σ θ) q w‖ ≤ C₀ * ‖join w‖) →
          (∀ σ θ x v, ‖join (fderiv ℝ (g σ θ).symm x v)‖ ≤ C₀ * ‖v‖ ∧
            ‖join (fderiv ℝ (f σ θ).symm x v)‖ ≤ C₀ * ‖v‖) →
          ∃ L : LabelCharts E.uniformDatum, L.plane = plane ∧ L.round = round ∧
            (∀ σ θ, L.graph σ θ 0 = g σ θ ∧ L.angular σ θ 0 = f σ θ) ∧
            L.Differentials (Icc 0 S) D ∧ ∀ σ θ,
              (∀ t ∈ Icc 0 S, ∀ q,
                L.graph σ θ t q = E.uniformDatum.flow σ θ (t,g σ θ q) ∧
                L.angular σ θ t q = E.uniformDatum.flow σ θ (t,f σ θ q)) ∧
              (∀ t ∈ Icc 0 S, ∀ x, ((L.graph σ θ t).symm x).1 = T.v σ (t,x) θ ∧
                ((L.angular σ θ t).symm x).1 = T.v σ (t,x) θ ∧
                label (round σ θ) ((L.angular σ θ t).symm x) =
                  Ψ (fun q => T.v σ (q.1,q.2.1) q.2.2) t θ x) ∧
              SliceDiffeo (Icc 0 S) (fun p : Event => (L.graph σ θ p.1).symm p.2)
                (fun p : ℝ × FaceLabels => L.graph σ θ p.1 p.2) ∧
              SliceDiffeo (Icc 0 S) (fun p : Event => (L.angular σ θ p.1).symm p.2)
                (fun p : ℝ × FaceLabels => L.angular σ θ p.1 p.2) := by
  obtain ⟨J₁,hJ₁,hB⟩ := exists_velocity_bound hΛ J ha hδ
  refine ⟨J₁,hJ₁,fun M C₀ hC₀ => ?_⟩
  obtain ⟨B,hB₀,hB⟩ := hB M
  have hK : 1 ≤ Real.exp B := Real.one_le_exp hB₀
  refine ⟨Real.exp B,C₀ * Real.exp B,hK,one_le_mul_of_one_le_of_one_le hC₀ hK,?_⟩
  intro c A p P Q hs S T E hJ hEa hEδ hM
  have hV := hB E hJ hEa hEδ hM
  let h := E.uniformDatum
  refine ⟨fun σ θ => ⟨h.flow σ θ,h.back σ θ,h.isFlow σ θ,fun t ht x =>
    ⟨(h.flow_displacement σ θ ht x).1,h.flow_differential (hV σ θ) ht x⟩⟩,?_⟩
  intro plane round g f hg hf hd hd'
  let L : LabelCharts h := .ofInitial plane round g f hg hf
  have h₀ (σ : Sign) (θ : Sphere) : L.graph σ θ 0 = g σ θ ∧ L.angular σ θ 0 = f σ θ := by
    have hz (e : FaceLabels ≃ₘ[ℝ] Space) (q : FaceLabels) :
        h.flow σ θ (0,e q) = e q := (h.isFlow σ θ).initial _
    constructor <;> refine Diffeomorph.ext fun q => ?_
    · change (dite _ _ _ : FaceLabels ≃ₘ[ℝ] Space) q = _
      rw [dif_pos (zero_time T)]
      exact hz _ q
    · change (dite _ _ _ : FaceLabels ≃ₘ[ℝ] Space) q = _
      rw [dif_pos (zero_time T)]
      exact hz _ q
  have H : L.Differentials {0} C₀ := by
    constructor <;> rintro σ θ t rfl
    · rw [(h₀ σ θ).1]
      exact fun q w => (hd σ θ q w).1
    · rw [(h₀ σ θ).1]
      exact fun x v => (hd' σ θ x v).1
    · rw [(h₀ σ θ).2]
      exact fun q w => (hd σ θ q w).2
    · rw [(h₀ σ θ).2]
      exact fun x v => (hd' σ θ x v).2
  refine ⟨L,rfl,rfl,h₀,L.differentials (zero_le_one.trans hC₀) H hV,fun σ θ => ⟨fun t ht q => ?_,
    fun t ht x => L.labels σ θ ht x,(L.graphChart σ θ).slices,(L.angularChart σ θ).slices⟩⟩
  have k := L.transported σ θ ht
  rw [← (h₀ σ θ).1,← (h₀ σ θ).2]
  exact ⟨k.1 q,k.2.2.1 q⟩

end Curvature.Strategy.Provisional
