import Curvature.Optical.FixedFace.Ordinary.Products

/-!
# Estimates that are uniform over a family of plane energies

For `st:first-optical:fixed-ordinary:energy`. The relation `f ≲ g` asks for one finite constant for
the whole family, so constants are chosen before the datum. The lemmas are the bulk, ray and
integrated product estimates in this form for plane energies with the same comparison constant.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Optical.FixedFace

open PlaneEnergy (rayNorm)
open Sharp (X)
open Sharp.Frame (SlabField Smooth)
open Planar (Base strip)

/-- `f ≤ C g` on the whole family with one finite constant. -/
def Dominated {ι : Type*} (f g : ι → ℝ≥0∞) : Prop := ∃ C : ℝ≥0, ∀ i, f i ≤ C * g i

@[inherit_doc] scoped infix:50 " ≲ " => Dominated

namespace Dominated

variable {ι : Type*} {f f₁ f₂ g g₁ g₂ w : ι → ℝ≥0∞}

theorem of_le (h : ∀ i, f i ≤ g i) : f ≲ g :=
  ⟨1,fun i => (h i).trans_eq (by rw [ENNReal.coe_one,one_mul])⟩

theorem of_real (C : ℝ) (h : ∀ i, f i ≤ ENNReal.ofReal C * g i) : f ≲ g := ⟨C.toNNReal,h⟩

theorem trans (h₁ : f ≲ g) (h₂ : g ≲ w) : f ≲ w := by
  obtain ⟨C,hC⟩ := h₁
  obtain ⟨D,hD⟩ := h₂
  exact ⟨C*D,fun i => (hC i).trans ((mul_le_mul_right (hD i) _).trans_eq
    (by rw [ENNReal.coe_mul,mul_assoc]))⟩

theorem le_of (h : ∀ i, f i ≤ g i) (hg : g ≲ w) : f ≲ w := (of_le h).trans hg

theorem add (h₁ : f₁ ≲ w) (h₂ : f₂ ≲ w) : (fun i => f₁ i + f₂ i) ≲ w := by
  obtain ⟨C,hC⟩ := h₁
  obtain ⟨D,hD⟩ := h₂
  exact ⟨C+D,fun i => (add_le_add (hC i) (hD i)).trans_eq (by rw [ENNReal.coe_add,add_mul])⟩

theorem mul (h₁ : f₁ ≲ g₁) (h₂ : f₂ ≲ g₂) : (fun i => f₁ i * f₂ i) ≲ fun i => g₁ i * g₂ i := by
  obtain ⟨C,hC⟩ := h₁
  obtain ⟨D,hD⟩ := h₂
  exact ⟨C*D,fun i => (mul_le_mul' (hC i) (hD i)).trans_eq
    (by rw [ENNReal.coe_mul,mul_mul_mul_comm])⟩

theorem scale (C : ℝ) (h : f ≲ w) : (fun i => ENNReal.ofReal C * f i) ≲ w :=
  (of_real C fun _ => le_rfl).trans h

/-- Factors at most one can be dropped. -/
theorem drop {q : ι → ℝ≥0∞} (hq : ∀ i, q i ≤ 1) : (fun i => q i * w i) ≲ w :=
  of_le fun i => (mul_le_mul_left (hq i) _).trans_eq (one_mul _)

end Dominated

variable {ι : Type*} {K : ℝ} {s : ι → ℝ} (H : ∀ i, PlaneEnergy K (s i)) {r r₁ r₂ : ℕ}
  {w w' : ι → ℝ≥0∞} {f g q : ι → Base → ℝ}

/-- Continuous functions whose weighted bulk norms are `≲ w`. -/
structure Controlled (w : ι → ℝ≥0∞) (f : ι → Base → ℝ) : Prop where
  continuous : ∀ i, ContinuousOn (f i) (strip (s i))
  bound : (fun i => eLpNorm (f i) 2 (H i).ν) ≲ w

namespace Controlled

variable {H}

theorem weaken (hf : Controlled H w f) (h : w ≲ w') : Controlled H w' f :=
  ⟨hf.continuous,hf.bound.trans h⟩

theorem add (hf : Controlled H w f) (hg : Controlled H w g) :
    Controlled H w fun i z => f i z + g i z :=
  ⟨fun i => (hf.continuous i).add (hg.continuous i),
    .le_of (fun i => eLpNorm_add_le ((H i).measured_bulk (hf.continuous i))
      ((H i).measured_bulk (hg.continuous i)) one_le_two) (hf.bound.add hg.bound)⟩

theorem scale (A : ℝ) (hf : Controlled H w f) : Controlled H w fun i z => A * f i z :=
  ⟨fun i => (hf.continuous i).const_mul A,.le_of (fun i =>
    (eLpNorm_const_smul_le (c := A) (f := f i)).trans_eq (by rw [Real.enorm_eq_ofReal_abs]))
      (hf.bound.scale |A|)⟩

theorem sum {κ : Type*} (t : Finset κ) {f : κ → ι → Base → ℝ} (h : ∀ j ∈ t, Controlled H w (f j)) :
    Controlled H w fun i z => ∑ j ∈ t, f j i z := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => continuousOn_const,.of_le fun i => by simp⟩
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem of_le (hf : ∀ i, ContinuousOn (f i) (strip (s i)))
    (h : ∀ i, ∀ z ∈ strip (s i), |f i z| ≤ g i z) (hg : Controlled H w g) : Controlled H w f :=
  ⟨hf,.le_of (fun i => (H i).norm_mono (fun z hz => (h i z hz).trans (le_abs_self _)) 2) hg.bound⟩

theorem length {F : ι → SlabField 0 r} (hF : ∀ i, Smooth (s i) (F i))
    (h : (fun i => (H i).bulk (F i) 2) ≲ w) : Controlled H w fun i => (H i).length (F i) :=
  ⟨fun i => (H i).length_continuous (hF i),h⟩

/-- The bulk norm of a field from a pointwise bound of its length. -/
theorem bulk {F : ι → SlabField 0 r} (hf : Controlled H w f)
    (h : ∀ i, ∀ z ∈ strip (s i), (H i).length (F i) z ≤ f i z) :
    (fun i => (H i).bulk (F i) 2) ≲ w :=
  .le_of (fun i => (H i).norm_mono (fun z hz => by
    rw [abs_of_nonneg ((H i).zero_le_length _ _)]
    exact (h i z hz).trans (le_abs_self _)) 2) hf.bound

/-- The square of a length from the fourth bulk norm. -/
theorem of_fourth {F : ι → SlabField 0 r} (hF : ∀ i, Smooth (s i) (F i))
    (h : (fun i => (H i).bulk (F i) 4 ^ 2) ≲ w) :
    Controlled H w fun i z => (H i).length (F i) z ^ 2 := by
  simp only [sq]
  exact ⟨fun i => ((H i).length_continuous (hF i)).mul ((H i).length_continuous (hF i)),
    .le_of (fun i => ((H i).bulk_four (hF i) (hF i)).trans_eq (sq _).symm) h⟩

theorem integrated (hf : Controlled H w f) : (fun i => (H i).I (f i)) ≲ w :=
  Dominated.trans (.of_real (√K * √2) fun i => (H i).I_two (hf.continuous i)) hf.bound

/-- A factor of ray norm at most `h` gains this size after integration. -/
theorem ray_integrated {h : ι → ℝ≥0∞} (hq : ∀ i, ContinuousOn (q i) (strip (s i)))
    (hr : ∀ i, rayNorm (s i) (q i) ≤ h i) (hf : Controlled H w f) :
    (fun i => (H i).I fun z => q i z * f i z) ≲ fun i => h i * w i :=
  Dominated.trans (.of_real (√K * √2) fun i => (H i).I_product (hq i) (hf.continuous i))
    ((Dominated.of_le hr).mul hf.bound)

end Controlled

/-- The transport estimate along the rays with a coefficient of ray norm at most one. -/
theorem ray_transport {F : ι → SlabField 0 r} (hF : ∀ i, Smooth (s i) (F i))
    (hq : ∀ i, ContinuousOn (q i) (strip (s i))) (hq₀ : ∀ i z, 0 ≤ q i z)
    (hr : ∀ i, rayNorm (s i) (q i) ≤ 1) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ i, ContinuousOn (f i) (strip (s i))) (hf₀ : ∀ i z, 0 ≤ f i z)
    (h : ∀ i, ∀ z ∈ strip (s i), (H i).length ((H i).DL (F i)) z ≤
      A * (q i z * (H i).length (F i) z) + f i z)
    (hc : (fun i => (H i).cap (F i) 2) ≲ w) (hI : (fun i => (H i).I (f i)) ≲ w) :
    (fun i => (H i).S (F i)) ≲ w := by
  refine Dominated.trans (.of_real (Real.exp A) fun i => (H i).ray_bound (hF i)
    ((hq i).const_mul A) (fun z _ => mul_nonneg hA (hq₀ i z)) (hf i) (fun z _ => hf₀ i z)
      (fun y => ?_) fun z hz => (h i z hz).trans_eq (by rw [mul_assoc]))
        ((hc.scale (√K)).add hI)
  have hi := (H i).ray_integral (hq i) zero_le_one ((hr i).trans_eq ENNReal.ofReal_one.symm) y
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hi hA).trans_eq (mul_one A)

/-- The bulk norm from the time supremum. -/
theorem bulk_of_ray {F : ι → SlabField 0 r} (hF : ∀ i, Smooth (s i) (F i))
    (h : (fun i => (H i).S (F i)) ≲ w) : (fun i => (H i).bulk (F i) 2) ≲ w :=
  Dominated.trans (.of_real (√K) fun i => (H i).bulk_S (hF i)) h

/-- Products with a factor of ray norm at most one. -/
theorem ray_controlled {F : ι → SlabField 0 r} (hF : ∀ i, Smooth (s i) (F i))
    (hq : ∀ i, ContinuousOn (q i) (strip (s i))) (hr : ∀ i, rayNorm (s i) (q i) ≤ 1)
    (h : (fun i => (H i).S (F i)) ≲ w) : Controlled H w fun i z => q i z * (H i).length (F i) z :=
  ⟨fun i => (hq i).mul ((H i).length_continuous (hF i)),
    Dominated.trans (.of_real (√K) fun i => ((H i).ray_product (hq i) (hF i)).trans
      (mul_le_mul_right ((mul_le_mul_left (hr i) _).trans_eq (one_mul _)) _)) h⟩

/-- The time supremum of a field bounded by two others. -/
theorem ray_add {F : ι → SlabField 0 r} {F₁ : ι → SlabField 0 r₁} {F₂ : ι → SlabField 0 r₂}
    (h₁ : ∀ i, Smooth (s i) (F₁ i)) (h₂ : ∀ i, Smooth (s i) (F₂ i)) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i, ∀ z ∈ strip (s i), (H i).length (F i) z ≤
      A * ((H i).length (F₁ i) z + (H i).length (F₂ i) z))
    (hs₁ : (fun i => (H i).S (F₁ i)) ≲ w) (hs₂ : (fun i => (H i).S (F₂ i)) ≲ w) :
    (fun i => (H i).S (F i)) ≲ w := by
  refine Dominated.trans (.of_real A fun i => ?_) (hs₁.add hs₂)
  have m₁ := ((H i).measurable_ray (h₁ i)).aestronglyMeasurable (μ := volume)
  have m₂ := ((H i).measurable_ray (h₂ i)).aestronglyMeasurable (μ := volume)
  refine le_trans ?_ (mul_le_mul_right (eLpNorm_add_le m₁ m₂ one_le_two) _)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (m₁.add m₂) (.of_forall fun x => ?_)
  rw [enorm_eq_self,enorm_eq_self]
  refine iSup₂_le fun t ht => (ENNReal.ofReal_le_ofReal (h i (t,x) ⟨ht,mem_univ x⟩)).trans ?_
  rw [ENNReal.ofReal_mul hA,ENNReal.ofReal_add ((H i).zero_le_length _ _)
    ((H i).zero_le_length _ _)]
  exact mul_le_mul_right (add_le_add
    (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 (s i)) => ENNReal.ofReal ((H i).length (F₁ i) (t,x))) t ht)
    (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 (s i)) =>
      ENNReal.ofReal ((H i).length (F₂ i) (t,x))) t ht)) _

end Curvature.Optical.FixedFace
