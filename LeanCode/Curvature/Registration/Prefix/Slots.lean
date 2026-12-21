import Curvature.Registration.Prefix.Slots.Array
import Curvature.Registration.Prefix.Slots.OrderBounds

/-!
# Representation at any chosen derivative slot

Lemma 130.13 (`jet:slot`). The coefficients are numerical, with the
same choice for all four directions. The normal clock, slice measure
and component conventions are those of the given terminal reference.
The weak estimate at order zero applies directly to the whole signed
Cartan error. No spectral representation is required.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Prefix.Slots

open Extension.Classical (Choices Setup)
open Jets (Majorants Coefficients)
local notation "A₄" => 𝓡∂ 4
universe u v w z a b

theorem split_at (J : List Slot) (r : ℕ) (hr : r < J.length) :
    ∃ P Q : List Slot, P.length = r ∧ P.length + 1 + Q.length = J.length ∧
      ∀ i, J.set r i = P ++ i::Q := by
  induction J generalizing r with
  | nil => simp at hr
  | cons a J ih =>
    cases r with
    | zero => exact ⟨[],J,rfl,by simp [Nat.add_comm],fun i => rfl⟩
    | succ r =>
      obtain ⟨P,Q,hp,hq,he⟩ := ih r (by simpa using hr)
      exact ⟨a::P,Q,by simp [hp],by simp only [List.length_cons]; omega,fun i =>
        congrArg (List.cons a) (he i)⟩

abbrev FreeCoeffs (n : ℕ) := Four → Index n → ℝ

def freeError {n : ℕ} (J : List Slot) (r : ℕ) (U : FreeCoeffs n) (i : Slot × Four) :
    Field.{u} :=
  w (J.set r i.1 ++ [i.2.1,i.2.2.1,i.2.2.2.1,i.2.2.2.2]) - lead (U i.2) i.1

def skewError {n : ℕ} (J : List Slot) (U : SkewCoeffs n) (i : Four) : Field.{u} :=
  w (J ++ [i.1,i.2.1,i.2.2.1,i.2.2.2]) - skewLead U i.1 i.2.1 i.2.2.1 i.2.2.2

theorem free_array (j : ℕ) (L C : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧
    ∀ {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
      {W : StripWindow.{u,v,w,z} K v₀} {A : SignedReference.{a,b} s cStar Cext M η}
      (I : Family.Base W F A) (D : ℕ → ℝ) (C₀ : ℝ),
      Majorants j D (F.C' * η) L → Coefficients I j D C₀ C →
      ∀ (J : List Slot) (n r : ℕ), J.length = n → r < n → n < j →
      ∃ U : FreeCoeffs n, (∀ i h, |U i h| ≤ B) ∧
        (∀ i, SmoothScalar A₄ (freeError J r U i I.cap.R)) ∧
        I.array3 (fun i => freeError J r U i I.cap.R) ≤
          ENNReal.ofReal (Fintype.card (Slot × Four) * (B * D n)) := by
  obtain ⟨B,hB,h⟩ := free_estimate.{u,v,w,z,a,b} j L C
  refine ⟨B,hB,?_⟩
  intro c s cStar Cext M η K v₀ F W A I D C₀ hD hc J n r hn hr hj
  obtain ⟨P,Q,_,hp,he⟩ := split_at J r (by omega)
  choose U hu hU using fun i : Four => h I D C₀ hD hc P Q n (hp.trans hn) hj
    i.1 i.2.1 i.2.2.1 i.2.2.2
  have hh (i : Slot × Four) : SmoothScalar A₄ (freeError J r U i I.cap.R) ∧
      I.scalar3 (freeError J r U i I.cap.R) ≤ ENNReal.ofReal (B*D n) := by
    rw [freeError,he,List.append_assoc,List.cons_append]
    exact hU i.2 i.1
  refine ⟨U,hu,fun i => (hh i).1,?_⟩
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  exact I.array_bound (fun i => (hh i).1) (fun i => (hh i).2)

theorem skew_array (j : ℕ) (L C : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧
    ∀ {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
      {W : StripWindow.{u,v,w,z} K v₀} {A : SignedReference.{a,b} s cStar Cext M η}
      (I : Family.Base W F A) (D : ℕ → ℝ) (C₀ : ℝ),
      Majorants j D (F.C' * η) L → Coefficients I j D C₀ C →
      ∀ (J : List Slot) (n : ℕ), J.length = n → n < j →
      ∃ U : SkewCoeffs n, (∀ b c e h, |U b c e h| ≤ B) ∧
        (∀ i, SmoothScalar A₄ (skewError J U i I.cap.R)) ∧
        (1 ≤ n → I.array3 (fun i => skewError J U i I.cap.R) ≤
          ENNReal.ofReal (Fintype.card Four * (B*D n))) ∧
        (n = 0 → I.arrayWeak3 (fun i => skewError J U i I.cap.R) ≤
          ENNReal.ofReal (C₀ * (F.C' * η))) := by
  obtain ⟨B,hB,h⟩ := skew_estimate.{u,v,w,z,a,b} j L C
  obtain ⟨V,hV⟩ := skew_zero.{a}
  obtain ⟨B₀,_,h₀⟩ := finite_upper (fun i : Slot × Slot × Slot × Index 0 =>
    |V i.1 i.2.1 i.2.2.1 i.2.2.2|)
  refine ⟨max B B₀,hB.trans (le_max_left _ _),?_⟩
  intro c s cStar Cext M η K v₀ F W A I D C₀ hD hc J n hn hj
  rcases Nat.eq_zero_or_pos n with rfl|hp
  · have hh := List.length_eq_zero_iff.mp hn
    subst J
    refine ⟨V,fun b c e i => (h₀ (b,c,e,i)).trans (le_max_right _ _),?_,fun h => by omega,?_⟩
    · intro i
      rw [skewError,List.nil_append,hV]
      exact signedZ_smooth _ _ _ _ _
    · intro _
      simp only [skewError,List.nil_append,hV]
      exact I.zero_array.trans_le hc.Z
  obtain ⟨U,hU,hu⟩ := h I D C₀ hD hc J n hn hj
  have hs (i : Four) := hu i.1 i.2.1 i.2.2.1 i.2.2.2
  refine ⟨U,fun b c e i => (hU b c e i).trans (le_max_left _ _),fun i => (hs i).1,?_,
    fun h => by omega⟩
  intro _
  have hd := I.size.1.le.trans (hD.lower _ hj.le)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  refine I.array_bound (fun i => (hs i).1) (fun i => ((hs i).2.1 hp).trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)

end Curvature.Registration.Prefix.Slots
