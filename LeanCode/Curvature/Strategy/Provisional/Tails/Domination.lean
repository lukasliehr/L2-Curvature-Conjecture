import Curvature.Strategy.Provisional.Straightening
import Curvature.Strategy.Provisional.Tails.CapLabels
import Curvature.Strategy.Provisional.Tails.Majorant

/-!
# Pointwise domination in space and in the labels

For `st:a28-optical-prefix:tails`. On the annulus `A_j` all screen lengths of the exterior fields
are at most `Ka_j` and on a fixed ball they are at most `K`. The transported charts move a point by
at most `√Λ` and keep the radius at time zero outside a ball. So a label of radius in
`[2^j,2^{j+1})` stays in `A_{j-1} ∪ A_j ∪ A_{j+1}` for all times. This bounds the lengths by one
profile `H`, both at the radius of the point and at the radius of its label.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.Tails

open Angular (Space Sphere)
open Dispersive.Rays (Fields TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical.NormalData (Sign)
open Optical.NormalizedPhase (join)
open ScreenJets (exists_ball_bound screen_jets)

variable {S Λ D : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {t : ℝ}

/-! ### Charts with an exact exterior -/

/-- A transported chart whose labels have the length `|x|` at time zero outside radius `3/2`, with
differentials bounded by `D` in both directions at all times. -/
structure Controlled (C : FaceChart T σ θ) (D : ℝ) : Prop where
  exterior : ∀ x : Space, 3/2 ≤ ‖x‖ → ‖join (C.inverse (0,x))‖ = ‖x‖
  forward : ∀ t ∈ Icc 0 S, ∀ q w : FaceLabels,
    ‖fderiv ℝ (fun q => C.X (t,q)) q w‖ ≤ D * ‖join w‖
  backward : ∀ t ∈ Icc 0 S, ∀ x v : Space,
    ‖join (fderiv ℝ (fun x => C.inverse (t,x)) x v)‖ ≤ D * ‖v‖

namespace Controlled
variable {C : FaceChart T σ θ} (H : Controlled C D)
include H

theorem radius_le (q : FaceLabels) : ‖C.X (0,q)‖ ≤ max (3/2) ‖join q‖ := by
  rcases le_total ‖C.X (0,q)‖ (3/2) with h | h
  · exact h.trans (le_max_left _ _)
  · have k := H.exterior _ h
    rw [C.slices.right 0 (zero_time T) q] at k
    exact k.symm.le.trans (le_max_right _ _)

/-- Labels outside a ball have the radius of their points at time zero. -/
theorem radius_eq {q : FaceLabels} (hq : 3/2 + 3*D < ‖join q‖) : ‖C.X (0,q)‖ = ‖join q‖ := by
  rcases le_total (3/2) ‖C.X (0,q)‖ with h | h
  · have k := H.exterior _ h
    rw [C.slices.right 0 (zero_time T) q] at k
    exact k.symm
  · obtain ⟨x,hx⟩ := exists_norm_eq Space (show (0:ℝ) ≤ 3/2 by norm_num)
    have hs : ContDiff ℝ ∞ fun y : Space => C.inverse (0,y) := C.slices.smooth.spatial (zero_time T)
    have hd (y : Space) : HasFDerivAt (fun y : Space => join (C.inverse (0,y)))
        ((join : FaceLabels →L[ℝ] Space).comp (fderiv ℝ (fun y => C.inverse (0,y)) y)) y :=
      (join : FaceLabels →L[ℝ] Space).hasFDerivAt.comp y
        (hs.differentiable (by simp) y).hasFDerivAt
    have hD : 0 ≤ D := by
      have := (norm_nonneg _).trans (H.backward 0 (zero_time T) 0 x)
      rw [hx] at this
      linarith
    have h₁ := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := D)
      (fun y _ => (hd y).hasFDerivWithinAt) (fun y _ => ContinuousLinearMap.opNorm_le_bound _ hD
        (H.backward 0 (zero_time T) y)) (mem_univ x) (mem_univ (C.X (0,q)))
    have h₂ := H.exterior x hx.ge
    have h₃ : ‖C.X (0,q) - x‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith)
    rw [C.slices.right 0 (zero_time T) q] at h₁
    have h₄ := norm_le_norm_add_norm_sub' (join q) (join (C.inverse (0,x)))
    have h₅ := mul_le_mul_of_nonneg_left h₃ hD
    linarith

/-- The points of a label stay in the neighbouring annuli of its radius. -/
theorem location (h : UniformDatum T Λ) {n : ℕ} (hn : 3/2 + 3*D ≤ 2^n) (h₀ : 3/2 ≤ (2:ℝ)^n)
    (hΛ : √Λ ≤ 2^n) (ht : t ∈ Icc 0 S) (q : FaceLabels) :
    (‖join q‖ < 2^(n+1) → ‖C.X (t,q)‖ ≤ 2^(n+2)) ∧
      ∀ j, n+1 ≤ j → 2^j ≤ ‖join q‖ → ‖join q‖ < 2^(j+1) →
        C.X (t,q) ∈ annulus (j-1) ∨ C.X (t,q) ∈ annulus j ∨ C.X (t,q) ∈ annulus (j+1) := by
  have hm : ‖C.X (t,q) - C.X (0,q)‖ ≤ 2^n := by
    rw [C.transport (h.isFlow σ θ) ht]
    refine ((h.flow_displacement σ θ ht _).1.trans ?_).trans hΛ
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (ht.2.trans T.le_one)
  have h₁ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hm)
  refine ⟨fun hq => ?_,fun j hj hq hq' => ?_⟩
  · have h₂ : ‖C.X (0,q)‖ ≤ 2^(n+1) := (H.radius_le q).trans (max_le
      (h₀.trans (pow_le_pow_right₀ one_le_two n.le_succ)) hq.le)
    have h₃ : (2:ℝ)^(n+2) = 2^(n+1) + 2*2^n := by ring
    linarith [h₁.2,(by positivity : (0:ℝ) < 2^n)]
  · obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
    have hk : (2:ℝ)^n ≤ 2^k := pow_le_pow_right₀ one_le_two (by omega)
    have e₁ : (2:ℝ)^(k+1) = 2*2^k := by ring
    have e₂ : (2:ℝ)^(k+1+1) = 4*2^k := by ring
    have e₃ : (2:ℝ)^(k+1+1+1) = 8*2^k := by ring
    have hp : (0:ℝ) < 2^k := by positivity
    rw [H.radius_eq (by linarith)] at h₁
    rw [Nat.add_sub_cancel]
    unfold annulus
    simp only [mem_setOf_eq]
    rw [e₂] at hq' ⊢
    rw [e₁] at hq ⊢
    rw [e₃]
    rcases le_total ‖C.X (t,q)‖ (2*2^k) with k₁ | k₁
    · exact .inl ⟨by linarith [h₁.1],k₁⟩
    rcases le_total ‖C.X (t,q)‖ (4*2^k) with k₂ | k₂
    · exact .inr (.inl ⟨k₁,k₂⟩)
    · exact .inr (.inr ⟨k₂,by linarith [h₁.2]⟩)

end Controlled

section Exterior
variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Preparation p} {Q : CutoffInput p} {hs : Q.d.η.toReal ≤ P.threshold}

/-- Both families of charts have an exact exterior. -/
theorem controlled {h : UniformDatum T Λ} (L : LabelCharts h) (hT : CapValues P Q hs T)
    (H : L.Differentials (Icc 0 S) D) (σ : Sign) (θ : Sphere) :
    Controlled (L.graphChart σ θ) D ∧ Controlled (L.angularChart σ θ) D :=
  ⟨⟨fun x hx => by
      rw [L.graphChart_inverse,L.graph_symm σ θ 0 (zero_time T),h.back_zero]
      exact graph_exterior hx hT σ _,
    H.graph σ θ,H.graph_symm σ θ⟩,
    ⟨fun x hx => by
      rw [L.angularChart_inverse,L.angular_symm σ θ 0 (zero_time T)]
      exact angular_exterior hx hT σ _,
    H.angular σ θ,H.angular_symm σ θ⟩⟩

variable (E : ExteriorData P Q hs Λ T) (o : T.slab.Oriented)

/-- One length is at most the sum over the list. -/
theorem single_le_total {F : Fields} {ℓ : ∀ r, ((ℝ × Space) [×r]→L[ℝ] ℝ) → ℝ}
    (hℓ : ∀ r G, 0 ≤ ℓ r G) {z : ℝ × Space} {f} (hf : f ∈ F) :
    ℓ f.1 (f.2 z θ) ≤ F.total ℓ z θ :=
  List.single_le_sum (fun r hr => by
    obtain ⟨f,-,rfl⟩ := List.mem_map.mp hr
    exact hℓ _ _) _ (List.mem_map_of_mem (f := fun f => ℓ f.1 (f.2 z θ)) hf)

/-- The five curvatures, the measured fields, the first jets and the coefficients are fields. -/
theorem sub_fields (o : T.slab.Oriented) (σ : Sign) : T.curvatures o σ ⊆ T.fields o σ ∧
    T.measured σ ⊆ T.fields o σ ∧ T.jets σ ⊆ T.fields o σ ∧ T.coefficients σ ⊆ T.fields o σ :=
  ⟨fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)),
    fun _ h => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)),
    fun _ h => List.mem_append_left _ (List.mem_append_right _ h),
    fun _ h => List.mem_append_right _ h⟩

/-- All screen lengths at a point are at most `b`. -/
def LengthsLe (o : T.slab.Oriented) (σ : Sign) (θ : Sphere) (z : ℝ × Space) (b : ℝ) : Prop :=
  ∀ f ∈ T.fields o σ, (T.phase σ).size z θ (f.2 z θ) ≤ b

theorem lengths_of_total {o : T.slab.Oriented} {x : Space} {b : ℝ} (ht : t ∈ Icc 0 S)
    (h : (T.fields o σ).screen T.slab (t,x) θ ≤ b) : LengthsLe o σ θ (t,x) b := fun f hf => by
  rw [size_observer (p := (t,x)) ht (T.projected_fields o σ (p := (t,x)) ht θ f hf)]
  exact (single_le_total (ℓ := fun _ => Optical.PhaseSlab.size T.slab (t,x))
    (fun _ _ => Optical.PhaseSlab.size_nonneg _ _) hf).trans h

/-- The bounds on the annuli and on a ball. -/
theorem exists_annulus_bound : ∃ J₁, E.J ≤ J₁ ∧ ∀ R : ℝ, ∃ K : ℝ, 1 ≤ K ∧
    ∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ x : Space,
      (‖x‖ ≤ R → |T.b σ (t,x) θ| + |(T.b σ (t,x) θ)⁻¹| ≤ K ∧ LengthsLe o σ θ (t,x) K) ∧
      ∀ j, J₁ ≤ j → x ∈ annulus j →
        |T.b σ (t,x) θ| + |(T.b σ (t,x) θ)⁻¹| ≤ K ∧ LengthsLe o σ θ (t,x) (K * E.a j) := by
  obtain ⟨J₀,hJ₀⟩ := eventually_atTop.mp (E.tendsto.eventually (eventually_le_nhds one_half_pos))
  let A₀ := √(∑' j, 2^(3*j) * E.a j^2)
  have hle (j : ℕ) : E.a j ≤ A₀ := by
    refine Real.le_sqrt_of_sq_le (le_trans ?_ (E.summable.le_tsum j fun i _ => by positivity))
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ one_le_two)
  obtain ⟨C,hC,hb⟩ := screen_jets E.one_le (Real.sqrt_nonneg _ : 0 ≤ A₀)
  refine ⟨max E.J J₀,le_max_left _ _,fun R => ?_⟩
  obtain ⟨M,hM,hr⟩ := exists_ball_bound T o 0 R
  have hΛ : 1 ≤ √Λ^3 := one_le_pow₀ (Real.one_le_sqrt.mpr E.one_le)
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hK : C + M ≤ √Λ^3 * (C + M) := le_mul_of_one_le_left (by positivity) hΛ
  refine ⟨√Λ^3 * (C + M),by linarith,fun σ θ t ht x => ⟨fun hx => ?_,fun j hj hx => ?_⟩⟩
  · obtain ⟨h₁,h₂⟩ := hr σ θ ht x (by simpa using hx)
    have h₃ := norm_nonneg (rayVelocity T σ θ (t,x))
    have h₄ : 0 ≤ (T.fields o σ).cartesian (t,x) θ := List.sum_nonneg fun r hr => by
      obtain ⟨f,-,rfl⟩ := List.mem_map.mp hr
      exact Optical.AngularGeometry.frameLength_nonneg _ _
    refine ⟨?_,lengths_of_total ht ((h₂ E.one_le fun v => (E.comparison t ht x v).1).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hC₀) (by positivity)))⟩
    have h₅ := norm_nonneg (Initial.Cap.ordered 1 (fun y => rayVelocity T σ θ (t,y)) x)
    linarith
  · have hj₁ : E.J ≤ j := (le_max_left _ _).trans hj
    have ha := E.a_nonneg j hj₁
    have hh : jets T σ θ t x 2 1 + curvatureLength T t x ≤ E.a j := by
      linarith [E.higher j hj₁ t ht x hx σ θ,jets_mono T σ θ t x (a := 2) (b := 1) (a' := 4)
        (b' := 3) (by norm_num) (by norm_num),curvatureGradient_nonneg T t x]
    obtain ⟨h₁,-,-,h₂⟩ := hb T o σ θ ht x (hle j) (E.lapse t ht x) (E.comparison t ht x)
      (E.column_mem hj₁ (hJ₀ j ((le_max_right _ _).trans hj)) ht hx σ θ) hh
    refine ⟨by linarith [norm_nonneg (rayVelocity T σ θ (t,x))],lengths_of_total ht (h₂.trans ?_)⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hM₀)
      (by positivity)) ha

/-- One profile bounds all screen lengths at the radius of the point and, in every controlled chart,
at the radius of the label. The null lapse and its inverse are bounded. -/
theorem exists_domination (D : ℝ) : ∃ (N : ℕ) (K : ℝ), 1 ≤ K ∧
    (∀ j, N ≤ j → 0 ≤ three E.a j) ∧
    (∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ x : Space,
      |T.b σ (t,x) θ| + |(T.b σ (t,x) θ)⁻¹| ≤ K ∧
        LengthsLe o σ θ (t,x) (K * profile N (three E.a) ‖x‖)) ∧
    ∀ (σ : Sign) (θ : Sphere) (C : FaceChart T σ θ), Controlled C D → ∀ t ∈ Icc 0 S,
      ∀ q : FaceLabels, LengthsLe o σ θ (t,C.X (t,q)) (K * profile N (three E.a) ‖join q‖) := by
  obtain ⟨J₁,hJ₁,hb⟩ := exists_annulus_bound E o
  obtain ⟨n₀,hn₀⟩ := pow_unbounded_of_one_lt (max (3/2 + 3*D) (max (3/2) √Λ)) one_lt_two
  let n := max n₀ J₁
  have hn : max (3/2 + 3*D) (max (3/2) √Λ) ≤ 2^n :=
    hn₀.le.trans (pow_le_pow_right₀ one_le_two (le_max_left _ _))
  have hn₁ := (le_max_left _ _).trans hn
  have hn₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn₃ := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨K,hK,hB⟩ := hb (2^(n+2))
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hJ (j : ℕ) (hj : n ≤ j) : J₁ ≤ j := (le_max_right _ _).trans hj
  have ha (j : ℕ) (hj : n ≤ j) : 0 ≤ E.a j := E.a_nonneg j (hJ₁.trans (hJ j hj))
  have hu (j : ℕ) (hj : n+1 ≤ j) : 0 ≤ three E.a j := add_nonneg (add_nonneg
    (ha _ (by omega)) (ha j (by omega))) (ha _ (by omega))
  have hmono {σ θ z} {r s : ℝ} (hrs : r ≤ s) (h : LengthsLe o σ θ z (K*r)) :
      LengthsLe o σ θ z (K*s) := fun f hf =>
    (h f hf).trans (mul_le_mul_of_nonneg_left hrs hK₀)
  have hone {σ θ z} (h : LengthsLe o σ θ z K) : LengthsLe o σ θ z (K*1) := by rwa [mul_one]
  refine ⟨n+1,K,hK,hu,fun σ θ t ht x => ?_,fun σ θ C H t ht q => ?_⟩
  · by_cases hx : ‖x‖ < 2^(n+1)
    · have h := (hB σ θ t ht x).1 (hx.le.trans (pow_le_pow_right₀ one_le_two (by omega)))
      refine ⟨h.1,?_⟩
      rw [profile_core hx]
      exact hone h.2
    · obtain ⟨j,hj,h₁,h₂,h₃⟩ := profile_piece (u := three E.a) (not_lt.mp hx)
      have h := (hB σ θ t ht x).2 j (hJ j (by omega)) ⟨h₁,h₂.le⟩
      refine ⟨h.1,?_⟩
      rw [h₃]
      refine hmono ?_ h.2
      unfold three
      linarith [ha (j-1) (by omega),ha (j+1) (by omega)]
  · obtain ⟨k₁,k₂⟩ := H.location E.uniformDatum hn₁ hn₂ hn₃ ht q
    by_cases hq : ‖join q‖ < 2^(n+1)
    · rw [profile_core hq]
      exact hone ((hB σ θ t ht _).1 (k₁ hq)).2
    · obtain ⟨j,hj,h₁,h₂,h₃⟩ := profile_piece (u := three E.a) (not_lt.mp hq)
      rw [h₃]
      have a₁ := ha (j-1) (by omega)
      have a₂ := ha j (by omega)
      have a₃ := ha (j+1) (by omega)
      rcases k₂ j hj h₁ h₂ with h | h | h
      · refine hmono ?_ ((hB σ θ t ht _).2 (j-1) (hJ _ (by omega)) h).2
        unfold three
        linarith
      · refine hmono ?_ ((hB σ θ t ht _).2 j (hJ _ (by omega)) h).2
        unfold three
        linarith
      · refine hmono ?_ ((hB σ θ t ht _).2 (j+1) (hJ _ (by omega)) h).2
        unfold three
        linarith

end Exterior

end Curvature.Strategy.Provisional.Tails
