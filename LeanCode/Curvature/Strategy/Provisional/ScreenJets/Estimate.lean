import Curvature.Strategy.Provisional.ScreenJets.Transport

/-!
# The pointwise estimates for the exterior fields

Lemma `st:fd152-3:screen-jets`, the estimates at one point, a cap included. The constant depends on
`Λ` and `A` only. Sums run over the lists and each array carries its Euclidean square sum. Only the
values of the jets at the point enter, and no derivative of the curvature.
-/

open Finset Module Set
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Strategy.Provisional.ScreenJets

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum Fields axis nablaL nablaP)
open Initial.Cap (ordered ordered_sq)
open Optical.AngularGeometry
open Optical.NormalData (Event Sign)
open Optical.PhaseSlab (size)
open Sobolev (directional)

variable {S : ℝ} {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {t : ℝ} {x : Space}
    {Λ N a A : ℝ}

/-- The Euclidean length of the array `(∂_i f)` is at most twice the norm of the differential. -/
theorem ordered_one_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Space → F)
    (x : Space) : ‖ordered 1 f x‖ ≤ 2 * ‖fderiv ℝ f x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [ordered_sq]
  refine (sum_le_card_nsmul univ _ (‖fderiv ℝ f x‖^2) fun a _ => ?_).trans ?_
  · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine ((fderiv ℝ f x).le_opNorm (Sobolev.axis (a 0))).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    simp [Sobolev.axis]
  · rw [card_univ,nsmul_eq_mul,mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simp
    norm_num

/-- All entries of all members of a list are at most `c`, and the ranks are at most three. -/
def Bounded (F : Fields) (p : Event) (θ : Sphere) (c : ℝ) : Prop :=
  ∀ f ∈ F, f.1 ≤ 3 ∧ ∀ I : Fin f.1 → Fin 3, |entry axis (f.2 p θ) I| ≤ c

/-- A common bound of all entries of a list bounds the sum of the lengths. -/
theorem cartesian_le {F : Fields} {p : Event} {c : ℝ} (hc : 0 ≤ c) (h : Bounded F p θ c) :
    F.cartesian p θ ≤ F.length * (27 * c) := by
  refine (List.sum_le_card_nsmul _ (27*c) fun s hs => ?_).trans_eq ?_
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hs
    obtain ⟨hr,hI⟩ := h f hf
    refine (array_le hc hI).trans (mul_le_mul_of_nonneg_right ?_ hc)
    rw [Fintype.card_fin]
    calc
      ((3:ℕ):ℝ)^f.1 ≤ ((3:ℕ):ℝ)^3 := pow_le_pow_right₀ (by norm_num) hr
      _ = 27 := by norm_num
  · rw [List.length_map,nsmul_eq_mul]

/-- The entries of `χ`. -/
theorem PointBound.chi_entry (h : PointBound T σ θ t x Λ N a) (ht : t ∈ Icc 0 S)
    (I : Fin 2 → Fin 3) : |entry axis (T.chi σ (t,x) θ) I| ≤ N*a := by
  have hc := h.c_nonneg
  refine (congrArg abs (entry_two axis _ I)).trans_le
    ((h.chi_value ht (axis (I 0)) (axis (I 1))).trans ?_)
  calc
    _ ≤ N*a*1*1 := by
      gcongr
      · exact axis_norm (I 0)
      · exact axis_norm (I 1)
    _ = _ := by ring

/-- The entries of `ζ`. -/
theorem PointBound.zeta_entry (h : PointBound T σ θ t x Λ N a) (ht : t ∈ Icc 0 S)
    (I : Fin 1 → Fin 3) : |entry axis (T.zeta σ (t,x) θ) I| ≤ N*a := by
  have hc := h.c_nonneg
  refine (congrArg abs (entry_one axis _ I)).trans_le ((h.zeta_value ht (axis (I 0))).trans ?_)
  exact (mul_le_mul_of_nonneg_left (axis_norm (I 0)) hc).trans_eq (mul_one _)

theorem Bounded.append {F G : Fields} {p : Event} {c : ℝ} (hF : Bounded F p θ c)
    (hG : Bounded G p θ c) : Bounded (F ++ G) p θ c :=
  fun f hf => (List.mem_append.mp hf).elim (hF f) (hG f)

namespace PointBound

variable (h : PointBound T σ θ t x Λ N a) (ht : t ∈ Icc 0 S) (ha : a ≤ A)
include h ht ha

omit ht in
/-- Terms of first degree are absorbed by the constant. -/
theorem absorb_one {i : ℕ} (hi : i ≤ 5) {c s : ℝ} (hc : c ∈ Icc (0:ℝ) 6) (hs : s ≤ c*(N^i*a)) :
    s ≤ 6*N^5*(1+A)*a :=
  absorb h.one_le h.nonneg ha hi (j := 0) (by norm_num) hc (d := 0) (by norm_num) (by linarith)

theorem bounded_curvatures (o : T.slab.Oriented) :
    Bounded (T.curvatures o σ) (t,x) θ (6*N^5*(1+A)*a) := by
  have k (v w : Fin 3) := h.curvature_value ht (axis_norm v) (axis_norm w)
  have h₄ {s : ℝ} (hs : s ≤ 2*(N^4*a)) := h.absorb_one ha (i := 4) (by norm_num) (by norm_num) hs
  have h₂ {s : ℝ} (hs : s ≤ 2*(N^2*a)) := h.absorb_one ha (i := 2) (by norm_num) (by norm_num) hs
  have h₀ {s : ℝ} (hs : s ≤ a) : s ≤ 6*N^5*(1+A)*a :=
    h.absorb_one ha (i := 0) (by norm_num) (c := 1) (by norm_num) (by linarith [pow_zero N])
  rw [Bounded,TransportedDatum.curvatures]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨by norm_num,fun I => (congrArg abs (entry_two axis _ I)).trans_le
      (h₄ (k (I 0) (I 1)).1)⟩,
    ⟨by norm_num,fun I => (congrArg abs (entry_one axis _ I)).trans_le (h₂ (k (I 0) (I 0)).2.1)⟩,
    ⟨by norm_num,fun I => (congrArg abs (entry_scalar axis _ I)).trans_le (h₀ (k 0 0).2.2.1)⟩,
    ⟨by norm_num,fun I => (congrArg abs (entry_scalar axis _ I)).trans_le
      (h₀ (h.sigma_value ht o))⟩,
    ⟨by norm_num,fun I => (congrArg abs (entry_one axis _ I)).trans_le
      (h₂ (k (I 0) (I 0)).2.2.2)⟩⟩

theorem bounded_measured : Bounded (T.measured σ) (t,x) θ (6*N^5*(1+A)*a) := by
  have h₁ {s : ℝ} (hs : s ≤ N*a) : s ≤ 6*N^5*(1+A)*a :=
    h.absorb_one ha (i := 1) (by norm_num) (c := 1) (by norm_num) (by linarith [pow_one N])
  rw [Bounded,TransportedDatum.measured]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨by norm_num,fun I => h₁ (h.chi_entry ht I)⟩,⟨by norm_num,fun I => h₁ (h.zeta_entry ht I)⟩,
    ⟨by norm_num,fun I => (congrArg abs (entry_one axis _ I)).trans_le
      (h.dTau_value ht ha (axis_norm (I 0)))⟩,
    ⟨by norm_num,fun I => (congrArg abs (entry_scalar axis _ I)).trans_le (h.mu_value ht ha)⟩,
    ⟨by norm_num,fun I => (congrArg abs (entry_scalar axis _ I)).trans_le (h.Bb_value ht ha)⟩⟩

theorem bounded_coefficients : Bounded (T.coefficients σ) (t,x) θ (6*N^5*(1+A)*a) := by
  have h₁ {s : ℝ} (hs : s ≤ N*a) : s ≤ 6*N^5*(1+A)*a :=
    h.absorb_one ha (i := 1) (by norm_num) (c := 1) (by norm_num) (by linarith [pow_one N])
  obtain ⟨k₁,k₂,k₃⟩ := h.first_value ha
  obtain ⟨d₁,d₂⟩ := jet_defect T σ θ ht x
  rw [Bounded,TransportedDatum.coefficients]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨⟨by norm_num,fun I => ?_⟩,⟨by norm_num,fun I => h₁ ?_⟩,⟨by norm_num,fun I => ?_⟩,
    ⟨by norm_num,fun I => ?_⟩⟩
  · exact (congrArg abs ((entry_scalar axis _ I).trans d₁)).trans_le k₁
  · refine (congrArg abs (entry_one axis _ I)).trans_le ((h.kappaBar_value ht _).trans ?_)
    exact (mul_le_mul_of_nonneg_left (axis_norm (I 0)) h.c_nonneg).trans_eq (mul_one _)
  · exact (congrArg abs ((entry_scalar axis _ I).trans (jet_tau T σ θ ht x))).trans_le k₃
  · exact (congrArg abs ((entry_scalar axis _ I).trans d₂)).trans_le k₂

private theorem nablaL_entries (I : Fin 2 → Fin 3) (I' : Fin 1 → Fin 3) :
    |entry axis (nablaL (T.phase σ) θ (fun q => T.chi σ q θ) (t,x)) I| ≤ 6*N^5*(1+A)*a ∧
      |entry axis (nablaL (T.phase σ) θ (fun q => T.zeta σ q θ) (t,x)) I'| ≤ 6*N^5*(1+A)*a := by
  let v (i : Fin 3) : Space := (axis i).2
  have hv (i : Fin 3) : ‖v i‖ ≤ 1 := axis_norm i
  have e₁ : axis ∘ I' = (![(0,v (I' 0))] : Fin 1 → ℝ × Space) :=
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  have e₂ : axis ∘ I = (![(0,v (I 0)),(0,v (I 1))] : Fin 2 → ℝ × Space) :=
    funext fun i => by fin_cases i <;> rfl
  rw [entry_eq axis (nablaL (T.phase σ) θ (fun q => T.chi σ q θ) (t,x)) I e₂,
    entry_eq axis (nablaL (T.phase σ) θ (fun q => T.zeta σ q θ) (t,x)) I' e₁]
  have k₁ := h.nablaL_chi_value ht ha (v := v (I 0)) (w := v (I 1)) (hv _) (hv _)
  have k₂ := h.nablaL_zeta_value ht ha (v := v (I' 0)) (hv _)
  exact ⟨k₁,k₂⟩

theorem bounded_jets : Bounded (T.jets σ) (t,x) θ (6*N^5*(1+A)*a) := by
  have h₁ {s : ℝ} (hs : s ≤ N*a) : s ≤ 6*N^5*(1+A)*a :=
    h.absorb_one ha (i := 1) (by norm_num) (c := 1) (by norm_num) (by linarith [pow_one N])
  have k₂ := h.nablaL_entries ht ha
  rw [Bounded,TransportedDatum.jets]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨⟨by norm_num,fun I => h₁ (h.chi_entry ht I)⟩,⟨by norm_num,fun I => h₁ (h.zeta_entry ht I)⟩,
    ⟨by norm_num,h.nablaP_chi_value ht ha⟩,⟨by norm_num,h.nablaP_zeta_value ht ha⟩,
    ⟨by norm_num,fun I => (k₂ I 0).1⟩,⟨by norm_num,fun I => (k₂ 0 I).2⟩⟩

/-- Every Cartesian entry of every field is bounded by `6N⁵(1+A)a`. -/
theorem bounded_fields (o : T.slab.Oriented) :
    Bounded (T.fields o σ) (t,x) θ (6*N^5*(1+A)*a) :=
  (((h.bounded_curvatures ht ha o).append (h.bounded_measured ht ha)).append
    (h.bounded_jets ht ha)).append (h.bounded_coefficients ht ha)

end PointBound

/-! ### The screen lengths -/

/-- The ranks of all fields are at most three. -/
theorem rank_le (T : TransportedDatum S) (o : T.slab.Oriented) (σ : Sign) :
    ∀ f ∈ T.fields o σ, f.1 ≤ 3 := by
  simp only [TransportedDatum.fields,TransportedDatum.curvatures,TransportedDatum.measured,
    TransportedDatum.jets,TransportedDatum.coefficients,List.cons_append,List.nil_append,
    List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  norm_num

section Screen

variable (T : TransportedDatum S) (o : T.slab.Oriented) (σ : Sign) (θ : Sphere)
    (ht : t ∈ Icc 0 S)
include ht

/-- The screen length of a field of rank `r` is at most `Λ^{r/2}` times its Cartesian length. -/
theorem screen_field_le (hΛ : 0 < Λ) (hg : ∀ v : Space, Λ⁻¹ * ‖v‖^2 ≤ T.slab.h t x v v) :
    ∀ f ∈ T.fields o σ,
      size T.slab (t,x) (f.2 (t,x) θ) ≤ √Λ^f.1 * frameLength axis (f.2 (t,x) θ) := fun f hf =>
  screen_le T ht hΛ hg σ θ (T.projected_fields o σ ht θ f hf)

theorem screen_total_le (hΛ : 1 ≤ Λ) (hg : ∀ v : Space, Λ⁻¹ * ‖v‖^2 ≤ T.slab.h t x v v) :
    (T.fields o σ).screen T.slab (t,x) θ ≤ √Λ^3 * (T.fields o σ).cartesian (t,x) θ := by
  rw [Fields.screen,Fields.cartesian,Fields.total,Fields.total,← List.sum_map_mul_left]
  refine List.sum_le_sum fun f hf => ?_
  exact (screen_field_le T o σ θ ht (zero_lt_one.trans_le hΛ) hg f hf).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (Real.one_le_sqrt.mpr hΛ) (rank_le T o σ f hf))
      (frameLength_nonneg _ _))

end Screen

/-- The pointwise estimates. The constant is chosen from `Λ` and `A` before the datum, the sign, the
angle and the point. The caps are included. -/
theorem screen_jets (hΛ : 1 ≤ Λ) (hA : 0 ≤ A) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S : ℝ} (T : TransportedDatum S) (o : T.slab.Oriented) (σ : Sign) (θ : Sphere) {t : ℝ},
      t ∈ Icc 0 S → ∀ (x : Space) {a : ℝ}, a ≤ A → T.slab.n (t,x) ∈ Icc (1/2:ℝ) 1 →
      (∀ v : Space, Λ⁻¹ * ‖v‖^2 ≤ T.slab.h t x v v ∧ T.slab.h t x v v ≤ Λ * ‖v‖^2) →
      ‖column T σ θ t x‖ ∈ Icc (1/2:ℝ) (3/2) →
      jets T σ θ t x 2 1 + curvatureLength T t x ≤ a →
      |T.b σ (t,x) θ| + |(T.b σ (t,x) θ)⁻¹| + ‖rayVelocity T σ θ (t,x)‖ ≤ C ∧
      (T.fields o σ).cartesian (t,x) θ + ‖ordered 1 (fun y => rayVelocity T σ θ (t,y)) x‖ ≤ C*a ∧
      (∀ f ∈ T.fields o σ,
        size T.slab (t,x) (f.2 (t,x) θ) ≤ √Λ^f.1 * frameLength axis (f.2 (t,x) θ)) ∧
      (T.fields o σ).screen T.slab (t,x) θ ≤ √Λ^3 * (C*a) := by
  obtain ⟨N,hN,hb⟩ := exists_pointBound hΛ A
  have h₅ : N ≤ N^5 := le_self_pow₀ hN (by norm_num)
  have h₁ : N^5 ≤ N^5*(1+A) := le_mul_of_one_le_right (by positivity) (by linarith)
  refine ⟨3242*(N^5*(1+A)),by linarith,fun T o σ θ t ht x a ha hn hg hp hj => ?_⟩
  have h := hb T σ θ ht x ha hn hg hp hj
  have hc : (T.fields o σ).cartesian (t,x) θ ≤ 3240*(N^5*(1+A))*a := by
    refine (cartesian_le ?_ (h.bounded_fields ht ha o)).trans_eq ?_
    · have := h.nonneg
      positivity
    · change (((20:ℕ):ℝ))*(27*(6*N^5*(1+A)*a)) = _
      push_cast
      ring
  have hd : ‖ordered 1 (fun y => rayVelocity T σ θ (t,y)) x‖ ≤ 2*(N^5*(1+A))*a :=
    (ordered_one_le _ x).trans (by
      have := mul_le_mul_of_nonneg_right (h₅.trans h₁) h.nonneg
      linarith [(h.dzeroth_le ht).2])
  have hs := (add_le_add hc hd).trans_eq (by ring : _ = 3242*(N^5*(1+A))*a)
  obtain ⟨hz₁,hz₂,hz₃,-,-⟩ := h.zeroth_le
  refine ⟨(add_le_add (add_le_add hz₁ hz₂) hz₃).trans (by linarith),hs,
    screen_field_le T o σ θ ht (zero_lt_one.trans_le hΛ) fun v => (hg v).1,
    (screen_total_le T o σ θ ht hΛ fun v => (hg v).1).trans ?_⟩
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (norm_nonneg _)).trans hs)
    (by positivity)

end Curvature.Strategy.Provisional.ScreenJets
