import Curvature.Connection.Temporal.Continuity.Source

/-!
# The estimate for the scalar model

For `st:connection:temporal-norms:continuity`, steps 3 to 5. The energy step applies to the entries
of `A₀` and of `∂ₜA₀`. The flat Laplacian of an entry of `A₀` differs from its source by products of
`G - δ` in `L⁶` and of b in `L⁶` with derivatives in `L²`, which gives the Hessian in `L^{3/2}`. The
frame derivatives of the conclusion are finite sums of products. One constant serves all models with
the same bound of the hypotheses.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology
noncomputable section

namespace Curvature.Connection.Temporal.Continuity

open Bel (ChartSmooth)
open Optical.NormalData (Event)
open FrameAlgebra (temporalFamily)

/-- The scalar entries of the conclusions, read for a predicate on an exponent and a field. -/
structure Model.Found (m : Model) (P : ℝ≥0∞ → (Event → ℝ) → Prop) : Prop where
  four : ∀ α β, P 4 (m.A 0 α β)
  top : ∀ α β, P ⊤ (m.A 0 α β)
  first_two : ∀ i α β, P 2 (m.along i (m.A 0 α β))
  first_three : ∀ i α β, P 3 (m.along i (m.A 0 α β))
  second : ∀ i j α β, P (3/2) (m.along i (m.along j (m.A 0 α β)))
  normal : ∀ α β, P (42/13) (m.normal (m.A 0 α β))
  normal_gradient : ∀ i α β, P (14/9) (m.along i (m.normal (m.A 0 α β)))

namespace Bounded

variable {D : Type*} {m : D → Model} {L : Fin 4 → Fin 4 → SignedList temporalFamily} {Λ : ℝ}
  {K : ℝ≥0} {p q r : ℝ≥0∞} (C : Bounded m L Λ K)
include C

local notation "𝐒" => fun d => Model.toSlab (m d)

/-- The increments of the inverse metric are paths at every exponent `q ≥ 2`. -/
theorem metric_increments (hq : 2 ≤ q) (α β : Fin 3) (d : D) (t : ℝ) (ht : t ∈ (m d).J) :
    Coulomb.Window.LpPath (m d).J q volume
      fun s (x : Harmonic.X) => (m d).G α β (s,x) - (m d).G α β (t,x) :=
  Unif.increments (S := 𝐒) (F := fun d => (m d).G α β) (fun d => (C.valid d).smooth_G α β)
    (C.metric le_rfl α β).value (C.metric_dot le_rfl α β) hq d ht

/-- The energy step for a field whose source is controlled. -/
theorem energy {Z : D → Event → ℝ} (hZ : ∀ d, ChartSmooth (m d).Ω (Z d)) (h₆ : Unif 𝐒 6 Z)
    (h₁ : ∀ γ, Unif 𝐒 2 fun d => (m d).dx γ (Z d))
    (h₂ : ∀ γ η, Unif 𝐒 2 fun d => (m d).dx γ ((m d).dx η (Z d)))
    (hH : Unif 𝐒 (42/41) fun d => (m d).op (m d).G (m d).drift (Z d))
    (hH' : Unif 𝐒 (6/5) fun d => (m d).op (m d).G (m d).drift (Z d)) :
    Unif 𝐒 (42/13) Z ∧ ∀ γ, Unif 𝐒 (14/9) fun d => (m d).dx γ (Z d) :=
  Unif.energy (S := 𝐒) (G := fun d => (m d).G) (b := fun d => (m d).drift)
    (fun d => (C.valid d).flux) (fun _ hq α β d t ht => C.metric_increments hq α β d t ht)
    (fun β => (C.drift (exponent_le (by simp) (by finiteness) (by norm_num))
      (exponent_le (by finiteness) (by simp) (by norm_num)) β).value)
    (fun β => (C.drift (by norm_num) (by norm_num) β).value) hZ h₆ h₁ h₂ hH hH'

/-- **Step 3** for the entries of `A₀`. -/
theorem entry_energy (α β : Fin 4) : Unif 𝐒 (42/13) fun d => (m d).A 0 α β :=
  (C.energy (C.time α β).smooth (C.time α β).value (fun γ => (C.time_part le_rfl α β γ).value)
    (C.time_hessian α β)
    (Unif.congr (.const_mul (exponent_le (by simp) (by finiteness) (by norm_num)) (sign α)
      (C.signed_first (L α β)).value) fun d _ hz => ((C.valid d).equation α β hz).symm)
    (Unif.congr (.const_mul (exponent_le (by simp) (by finiteness) (by norm_num)) (sign α)
      (C.signed_second (L α β)).value) fun d _ hz => ((C.valid d).equation α β hz).symm)).1

/-- The source of the time derivative at p, with `1/q + 1/2 = 1/p`. -/
theorem dot_source (hp : 1 ≤ p) (h₂ : 2 ≤ q) (h₆ : q ≤ 6) (h : q⁻¹ + 2⁻¹ = p⁻¹) (α β : Fin 4)
    (hs : Rated 𝐒 p fun d => (m d).signed (L α β)) :
    Unif 𝐒 p fun d => (m d).op (m d).G (m d).drift ((m d).dt ((m d).A 0 α β)) := by
  have h₃ : Unif 𝐒 p fun d => (m d).op (fun γ η => (m d).dt ((m d).G γ η))
      (fun η => (m d).dt ((m d).drift η)) ((m d).A 0 α β) :=
    .add hp (.sum _ hp fun γ _ => .sum _ hp fun η _ => .mul h hp (C.metric_dot h₂ γ η)
      (C.time_hessian α β γ η)) (.sum _ hp fun η _ => .mul h hp (C.drift h₂ h₆ η).rate
        (C.time_part le_rfl α β η).value)
  exact Unif.congr (.sub hp (Rated.const_mul hp (sign α) hs).rate h₃) fun d _ hz =>
    ((C.valid d).equation_dot α β hz).symm

/-- **Step 3** for the time derivative of the entries of `A₀`. -/
theorem dot_energy (α β : Fin 4) : Unif 𝐒 (42/13) (fun d => (m d).dt ((m d).A 0 α β)) ∧
    ∀ γ, Unif 𝐒 (14/9) fun d => (m d).dx γ ((m d).dt ((m d).A 0 α β)) :=
  C.energy (fun d => Slab.der_smooth ((C.time α β).smooth d)) (C.time α β).rate
    (C.time_dot_part le_rfl α β) (C.time_dot_hessian α β)
    (C.dot_source (q := 21/10) (exponent_le (by simp) (by finiteness) (by norm_num))
      (exponent_le (by simp) (by finiteness) (by norm_num))
      (exponent_le (by finiteness) (by simp) (by norm_num))
      (exponent_sum (by simp) (by simp) (by simp) (by norm_num)) α β (C.signed_first _))
    (C.dot_source (q := 3) (exponent_le (by simp) (by finiteness) (by norm_num))
      (by norm_num) (by norm_num)
      (exponent_sum (by simp) (by simp) (by simp) (by norm_num)) α β (C.signed_second _))

/-- **Step 4.** The Euclidean Hessian. -/
theorem hessian (α β : Fin 4) (γ η : Fin 3) :
    Unif 𝐒 (3/2) fun d => (m d).dx γ ((m d).dx η ((m d).A 0 α β)) := by
  have hp : (1 : ℝ≥0∞) ≤ 3/2 := exponent_le (by simp) (by finiteness) (by norm_num)
  have he : (6 : ℝ≥0∞)⁻¹ + 2⁻¹ = (3/2)⁻¹ :=
    exponent_sum (by simp) (by simp) (by simp) (by norm_num)
  refine Unif.hessian (S := 𝐒) (C.time α β).smooth (C.time α β).value
    (fun γ => (C.time_part le_rfl α β γ).value) ?_ γ η
  refine Unif.congr (.sub hp (.sub hp (.const_mul hp (sign α) (C.signed_third (L α β)).value)
    (.sum Finset.univ hp fun γ _ => .sum Finset.univ hp fun η _ =>
      .mul he hp (C.metric_six γ η) (C.time_hessian α β γ η)))
    (.sum Finset.univ hp fun η _ => .mul he hp (C.drift (by norm_num) le_rfl η).value
      (C.time_part le_rfl α β η).value)) fun d z hz => ?_
  have h := (C.valid d).equation α β hz
  dsimp only at h ⊢
  rw [← h,Slab.op]
  simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true]
  ring

/-- Step 5. The frame derivatives. -/
theorem along_path {F : D → Event → ℝ} (hp : 1 ≤ p) (i : Fin 3)
    (h : ∀ α, Unif 𝐒 p fun d => (m d).dx α (F d)) : Unif 𝐒 p fun d => (m d).along i (F d) :=
  .sum _ hp fun α _ => .top_mul hp (C.frame i α).value (h α)

theorem second_path (i j : Fin 3) (α β : Fin 4) :
    Unif 𝐒 (3/2) fun d => (m d).along i ((m d).along j ((m d).A 0 α β)) := by
  have hp : (1 : ℝ≥0∞) ≤ 3/2 := exponent_le (by simp) (by finiteness) (by norm_num)
  have he : (6 : ℝ≥0∞)⁻¹ + 2⁻¹ = (3/2)⁻¹ :=
    exponent_sum (by simp) (by simp) (by simp) (by norm_num)
  exact Unif.congr (.sum _ hp fun γ _ => .sum _ hp fun η _ => .add hp
    (.top_mul hp (.top_mul le_top (C.frame i γ).value (C.frame j η).value) (C.hessian α β γ η))
    (.mul he hp (.top_mul (by norm_num) (C.frame i γ).value
      ((C.frame_spaced (by norm_num) j η).part γ)) (C.time_part le_rfl α β η).value))
    fun d _ hz => ((C.valid d).along_along i j ((C.time α β).smooth d) hz).symm

theorem normal_path (α β : Fin 4) : Unif 𝐒 (42/13) fun d => (m d).normal ((m d).A 0 α β) :=
  .top_mul (exponent_le (by simp) (by finiteness) (by norm_num)) C.inverse.value
    (C.dot_energy α β).1

/-- The spatial derivatives of the inverse lapse in `L³`. -/
theorem inverse_part (γ : Fin 3) : Unif 𝐒 3 fun d => (m d).dx γ fun z => ((m d).n z)⁻¹ := by
  refine Unif.congr (.neg (by norm_num) (.top_mul (by norm_num) (.top_mul le_top C.inverse.value
    C.inverse.value) ((C.lapse_spaced (r := 3) (by norm_num)).part γ))) fun d z hz => ?_
  have hV := C.valid d
  have h₁ : (m d).dx γ (fun y => (m d).n y * ((m d).n y)⁻¹) z = 0 := by
    have he : EqOn (fun y => (m d).n y * ((m d).n y)⁻¹) (fun _ => 1) (m d).Ω :=
      fun y hy => mul_inv_cancel₀ (hV.lapse_pos y hy).ne'
    exact (Slab.der_congr he hz).trans
      (congrFun (Slab.der_const (S := (m d).toSlab) (v := ((0:ℝ),Sobolev.axis γ)) 1) z)
  have h₂ := (Slab.der_mul (v := ((0:ℝ),Sobolev.axis γ)) hV.smooth_n hV.smooth_inverse
    hz).symm.trans h₁
  have hn := (hV.lapse_pos z hz).ne'
  dsimp only at h₂ ⊢
  field_simp
  field_simp at h₂
  linarith

theorem normal_gradient_path (i : Fin 3) (α β : Fin 4) :
    Unif 𝐒 (14/9) fun d => (m d).along i ((m d).normal ((m d).A 0 α β)) := by
  have hp : (1 : ℝ≥0∞) ≤ 14/9 := exponent_le (by simp) (by finiteness) (by norm_num)
  have he : (3 : ℝ≥0∞)⁻¹ + (42/13)⁻¹ = (14/9)⁻¹ :=
    exponent_sum (by simp) (by simp) (by simp) (by norm_num)
  refine C.along_path hp i fun γ => Unif.congr (.add hp (.mul he hp (C.inverse_part γ)
    (C.dot_energy α β).1) (.top_mul hp C.inverse.value ((C.dot_energy α β).2 γ))) fun d _ hz =>
      (Slab.der_mul (C.valid d).smooth_inverse (Slab.der_smooth ((C.time α β).smooth d)) hz).symm

/-- One constant bounds the seven conclusions for all members of the class. -/
theorem found : ∀ᶠ K' : ℝ≥0 in atTop, ∀ d, (m d).Found (Ctl (m d).toSlab K') := by
  have h₄ (α β : Fin 4) : Unif 𝐒 4 fun d => (m d).A 0 α β :=
    .between (by simp) (exponent_le (by finiteness) (by simp) (by norm_num))
      (by norm_num) (C.entry_energy α β) (C.time α β).value
  filter_upwards [eventually_all.mpr fun α => eventually_all.mpr fun β => (h₄ α β).eventually,
    eventually_all.mpr fun α => eventually_all.mpr fun β => (C.time_top α β).eventually,
    eventually_all.mpr fun i => eventually_all.mpr fun α => eventually_all.mpr fun β =>
      (C.along_path one_le_two i fun γ => (C.time_part le_rfl α β γ).value).eventually,
    eventually_all.mpr fun i => eventually_all.mpr fun α => eventually_all.mpr fun β =>
      (C.along_path (p := 3) (by norm_num) i fun γ =>
        (C.time_part (by norm_num) α β γ).value).eventually,
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun α =>
      eventually_all.mpr fun β => (C.second_path i j α β).eventually,
    eventually_all.mpr fun α => eventually_all.mpr fun β => (C.normal_path α β).eventually,
    eventually_all.mpr fun i => eventually_all.mpr fun α => eventually_all.mpr fun β =>
      (C.normal_gradient_path i α β).eventually] with K' k₁ k₂ k₃ k₄ k₅ k₆ k₇ d
  exact ⟨fun α β => k₁ α β d,fun α β => k₂ α β d,fun i α β => k₃ i α β d,fun i α β => k₄ i α β d,
    fun i j α β => k₅ i j α β d,fun α β => k₆ α β d,fun i α β => k₇ i α β d⟩

end Bounded

/-- **The estimate for the model.** The constant depends only on the lists, the ellipticity ratio
and the bound of the hypotheses. -/
theorem Model.estimate (L : Fin 4 → Fin 4 → SignedList temporalFamily) (Λ : ℝ) (K : ℝ≥0) :
    ∃ K' : ℝ≥0, ∀ m : Model, m.Valid L Λ → m.Given (Ctl m.toSlab K) →
      m.Found (Ctl m.toSlab K') := by
  let D := {m : Model // m.Valid L Λ ∧ m.Given (Ctl m.toSlab K)}
  have C : Bounded (fun d : D => d.1) L Λ K := ⟨fun d => d.2.1,fun d => d.2.2⟩
  obtain ⟨K',h⟩ := C.found.exists
  exact ⟨K',fun m hV hG => h ⟨m,hV,hG⟩⟩

end Curvature.Connection.Temporal.Continuity
