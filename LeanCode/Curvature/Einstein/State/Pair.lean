import Curvature.Einstein.State.Basic
import Curvature.Einstein.TameProduct

/-!
# Two blocks in a family of jet products

For `st:fd029-1:normalized-energy`, keep the background and iterated
fields in a two-slot Hilbert sum. At order two only a single factor
may use the second slot, so a low bound on the second field is then
unnecessary.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Einstein.Iteration

open Weighted (MemSobolev unweightedNorm derivative vol)

abbrev Pair (E : Type*) := PiLp 2 (fun _ : Fin 2 => E)

variable {E : Type*}

def pair (f g : Domain → E) (x : Domain) : Pair E := WithLp.toLp 2 ![f x,g x]

@[simp] theorem pair_proj₀ (f g : Domain → E) (x : Domain) : pair f g x 0 = f x := rfl
@[simp] theorem pair_proj₁ (f g : Domain → E) (x : Domain) : pair f g x 1 = g x := rfl

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Domain → E} {m r : ℕ}

theorem pair_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (pair f g) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · exact hf
  · exact hg

variable [FiniteDimensional ℝ E]

private def insertSlot (i : Fin 2) : E →L[ℝ] Pair E :=
  LinearMap.toContinuousLinearMap {
    toFun := PiLp.single 2 (β := fun _ : Fin 2 => E) i
    map_add' := by
      intro u v
      ext j
      simp only [PiLp.single_apply, PiLp.add_apply]
      split <;> simp
    map_smul' := by
      intro c u
      ext j
      simp only [PiLp.single_apply, PiLp.smul_apply,RingHom.id_apply]
      split <;> simp }

theorem pair_mem (hf : MemSobolev ⊤ m f) (hg : MemSobolev ⊤ m g) :
    MemSobolev ⊤ m (pair f g) := by
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ (Pair E)
  have he : pair f g = (insertSlot 0 ∘ f) - ((-insertSlot 1) ∘ g) := by
    funext x
    ext i
    change pair f g x i = PiLp.single 2 (β := fun _ : Fin 2 => E) 0 (f x) i - (-(PiLp.single 2 (β := fun _ : Fin 2 => E) 1 (g x) : Pair E)) i
    fin_cases i <;> simp
  rw [he]
  exact (hf.linear _).sub (hg.linear _)

theorem pair_sq (hf : MemSobolev ⊤ m f) (hg : MemSobolev ⊤ m g) :
    unweightedNorm ⊤ m (pair f g) ^ 2 = unweightedNorm ⊤ m f ^ 2 + unweightedNorm ⊤ m g ^ 2 := by
  letI := FiniteDimensional.complete ℝ E
  letI := FiniteDimensional.complete ℝ (Pair E)
  have hp := pair_mem hf hg
  rw [Weighted.unweightedNorm_sq,Weighted.unweightedNorm_sq,Weighted.unweightedNorm_sq]
  unfold Weighted.unweightedSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h₀ : derivative ⊤ α.val f =ᵐ[vol ⊤]
      fun x => derivative ⊤ α.val (pair f g) x 0 :=
    hp.1.derivative_linear (PiLp.proj 2 (fun _ : Fin 2 => E) 0) α
  have h₁ : derivative ⊤ α.val g =ᵐ[vol ⊤]
      fun x => derivative ⊤ α.val (pair f g) x 1 :=
    hp.1.derivative_linear (PiLp.proj 2 (fun _ : Fin 2 => E) 1) α
  rw [Weighted.eLpNorm_two_sq,Weighted.eLpNorm_two_sq,Weighted.eLpNorm_two_sq,
    ← lintegral_add_left' ((hf.1.derivative_local α).aestronglyMeasurable.enorm.pow_const _)]
  apply lintegral_congr_ae
  filter_upwards [h₀,h₁] with x hx hy
  rw [hx,hy,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

theorem size_pair_le (hf : MemSobolev ⊤ m f) (hg : MemSobolev ⊤ m g) :
    size m (pair f g) ≤ size m f + size m g := by
  unfold size
  apply le_of_sq_le_sq _ (by positivity)
  rw [← ENNReal.toReal_pow,pair_sq hf hg,ENNReal.toReal_add (ENNReal.pow_ne_top hf.2.ne)
    (ENNReal.pow_ne_top hg.2.ne), ENNReal.toReal_pow,ENNReal.toReal_pow]
  nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := unweightedNorm ⊤ m f))
    (ENNReal.toReal_nonneg (a := unweightedNorm ⊤ m g))]

private theorem distinguished {ι : Type*} [DecidableEq ι] (S : Finset ι) (slot : ι → Fin 2)
    (hs : S.Nonempty) (hy : (S.filter fun i => slot i = 1).card ≤ 1) :
    ∃ i ∈ S, ∀ j ∈ S.erase i, slot j = 0 := by
  by_cases hh : ∃ i ∈ S, slot i = 1
  · obtain ⟨i,hi,he⟩ := hh
    refine ⟨i,hi,fun j hj => ?_⟩
    have hl : slot j ≠ 1 := fun h =>
      (Finset.mem_erase.mp hj).1 (Finset.card_le_one.mp hy j
        (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hj,h⟩) i (Finset.mem_filter.mpr ⟨hi,he⟩))
    omega
  · push Not at hh
    obtain ⟨i,hi⟩ := hs
    refine ⟨i,hi,fun j hj => ?_⟩
    have := hh j (Finset.mem_of_mem_erase hj)
    omega

omit [FiniteDimensional ℝ E] in
private theorem slot_product_two {ι : Type*} (S : Finset ι) (slot : ι → Fin 2)
    (H : ℝ) (hH : 1 ≤ H) (hs : S.Nonempty) (hy : (S.filter fun i => slot i = 1).card ≤ 1)
    (hm : MemSobolev ⊤ 2 f) (hn : MemSobolev ⊤ 2 g) (hl : size 2 f ≤ H) :
    ∏ i ∈ S, unweightedNorm ⊤ 2 (fun x => pair f g x (slot i)) ≤
      ENNReal.ofReal (2*H) ^ (S.card-1) * ENNReal.ofReal (size 2 f + size 2 g) := by
  classical
  obtain ⟨i,hi,hz⟩ := distinguished S slot hs hy
  have he : unweightedNorm ⊤ 2 f = ENNReal.ofReal (size 2 f) :=
    (ENNReal.ofReal_toReal hm.2.ne).symm
  have he' : unweightedNorm ⊤ 2 g = ENNReal.ofReal (size 2 g) :=
    (ENNReal.ofReal_toReal hn.2.ne).symm
  let A := fun j => unweightedNorm ⊤ 2 (fun x => pair f g x (slot j))
  have h₀ (j) (hj : j ∈ S.erase i) : A j ≤ ENNReal.ofReal (2*H) := by
    unfold A
    simp only [hz j hj,pair_proj₀,he]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h₁ : A i ≤ ENNReal.ofReal (size 2 f + size 2 g) := by
    rw [ENNReal.ofReal_add (show 0 ≤ size 2 f from ENNReal.toReal_nonneg)
      (show 0 ≤ size 2 g from ENNReal.toReal_nonneg),← he,← he']
    unfold A
    rcases (show slot i = 0 ∨ slot i = 1 by omega) with h|h
    · simp only [h,pair_proj₀]; exact le_add_of_nonneg_right (zero_le)
    · simp only [h,pair_proj₁]; exact le_add_of_nonneg_left (zero_le)
  rw [← S.prod_erase_mul A hi]
  have hb := Finset.prod_le_prod' h₀
  rw [Finset.prod_const, Finset.card_erase_of_mem hi] at hb
  exact mul_le_mul' hb h₁

/-- At most one occurrence of the second field is enough to dispense
with its H² bound at order two. -/
theorem tame_pair {ι : Type*} (S : Finset ι) (β : ι → Weighted.Index) (slot : ι → Fin 2)
    (hr : 2 ≤ r) (H : ℝ) (hH : 1 ≤ H) (hs : S.Nonempty)
    (hb : ∑ i ∈ S, Weighted.degree (β i) ≤ r)
    (hy : (S.filter fun i => slot i = 1).card ≤ 1)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hm : MemSobolev ⊤ r f) (hn : MemSobolev ⊤ r g)
    (hl : size 2 f ≤ H) (hl' : 3 ≤ r → size 2 g ≤ H) :
    eLpNorm (jetProduct S β (fun i x => pair f g x (slot i))) 2 volume ≤
      ENNReal.ofReal ((tameConstant r S.card).toReal * (2*H)^(S.card-1) *
        (size r f + size r g)) := by
  have h₀ : 0 ≤ 2 * H := by linarith
  rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg h₀ _)),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (tameConstant_finite _ _).ne,
    ENNReal.ofReal_pow h₀]
  rcases hr.eq_or_lt with hr|hr
  · subst r
    have hc (i : ι) (_ : i ∈ S) : ContDiff ℝ ∞ (fun x => pair f g x (slot i)) :=
      (contDiff_piLp 2).mp (pair_smooth hf hg) (slot i)
    have hw (i : ι) (_ : i ∈ S) : MemSobolev ⊤ 2 (fun x => pair f g x (slot i)) :=
      (pair_mem hm hn).linear (PiLp.proj 2 (fun _ : Fin 2 => E) (slot i))
    rw [mul_assoc]
    exact (tame_product_two hs hb hc hw).trans
      (mul_le_mul_right (slot_product_two S slot H hH hs hy hm hn hl) _)
  · have hs' := pair_mem hm hn
    have hw : unweightedNorm ⊤ 2 (pair f g) ≤ ENNReal.ofReal (2*H) := by
      have hh := size_pair_le (hm.lower_order hr.le) (hn.lower_order hr.le)
      have hh' : size 2 (pair f g) ≤ 2*H := by linarith [hl' hr]
      exact (ENNReal.ofReal_toReal (hs'.lower_order hr.le).2.ne).symm.trans_le
        (ENNReal.ofReal_le_ofReal hh')
    have hu : unweightedNorm ⊤ r (pair f g) ≤ ENNReal.ofReal (size r f + size r g) :=
      (ENNReal.ofReal_toReal hs'.2.ne).symm.trans_le (ENNReal.ofReal_le_ofReal (size_pair_le hm hn))
    exact (tame_product_slots hs hr.le hb (pair_smooth hf hg) hs' slot).trans
      (mul_le_mul' (mul_le_mul_right (pow_le_pow_left₀ (zero_le) hw _) _) hu)

end Curvature.Einstein.Iteration
