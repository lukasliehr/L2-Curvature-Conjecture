import Curvature.Sharp.SingleBlock.Path

/-!
# Products of a varying and a fixed spatial factor

The two estimates distinguish the factors by their time dependence.
Only one slice supremum is needed, and only on the lower frequency.
All comparisons use extended norms up to the final integrals.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp.SingleBlock

variable {T : ℝ} {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G]
    {v : ℝ × X → E} {u : ℝ × X → F} {w : X → G}

def fixed (w : X → G) (z : ℝ × X) := w z.2

omit [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] in
theorem fixed_apply (w : X → G) (z : ℝ × X) : fixed w z = w z.2 := rfl

def triple (v : ℝ × X → E) (u : ℝ × X → F) (w : ℝ × X → G) (z : ℝ × X) :=
  ‖v z‖ * ‖u z‖ * ‖w z‖

theorem triple_swap (v : ℝ × X → E) (u : ℝ × X → F) (w : ℝ × X → G) :
    triple v u w = triple v w u := funext fun _ => mul_right_comm _ _ _

theorem triple_nonneg (v : ℝ × X → E) (u : ℝ × X → F) (w : ℝ × X → G) (z) :
    0 ≤ triple v u w z := by unfold triple; positivity

theorem fixed_two (hv : AEStronglyMeasurable v (slab T)) (hw : MemLp w 2 volume) :
    eLpNorm (fun z => ‖v z‖ * ‖w z.2‖) 2 (slab T) ≤ Q T v * eLpNorm w 2 volume := by
  rw [← xt_two (u := fun z => ‖v z‖ * ‖w z.2‖) (hv.norm.mul hw.1.comp_snd.norm),xt]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hw.1 ?_
  filter_upwards [ray_le T v] with x hx
  rw [enorm_eq_self,mul_comm (Q T v)]
  refine le_trans ?_ (mul_le_mul_right hx _)
  have he : (fun t => ‖v (t,x)‖ * ‖w x‖) = ‖w x‖ • (fun t => ‖v (t,x)‖) :=
    funext fun _ => mul_comm _ _
  rw [he,eLpNorm_const_smul,enorm_norm,eLpNorm_norm]

theorem two_product {f : ℝ × X → ℝ} (hf : AEStronglyMeasurable f (slab T))
    (hv : MemLp v 2 (slab T)) (hu : MemLp u 2 (slab T))
    (hb : ∀ᵐ z ∂slab T, ‖f z‖ ≤ ‖v z‖ * ‖u z‖) :
    Integrable f (slab T) ∧ eLpNorm f 1 (slab T) ≤ eLpNorm v 2 (slab T) * eLpNorm u 2 (slab T) := by
  have he := eLpNorm_le_mul_of_ae_le_mul (p := 2) (q := 2) (r := 1) hv.1 hu.1 zero_le_one
    (h := f) (by simpa only [one_mul] using hb)
  rw [ENNReal.ofReal_one,one_mul] at he
  exact ⟨memLp_one_iff_integrable.mp ⟨hf,he.trans_lt (ENNReal.mul_lt_top hv.2 hu.2)⟩,he⟩

theorem triple_Q (hv : AEStronglyMeasurable v (slab T)) (hQ : Q T v < ⊤)
    (hu : MemLp u 2 (slab T)) (hw : MemLp w 2 volume) :
    Integrable (triple v u (fixed w)) (slab T) ∧
    eLpNorm (triple v u (fixed w)) 1 (slab T) ≤
      Q T v * eLpNorm u 2 (slab T) * eLpNorm w 2 volume := by
  have hm : MemLp (fun z => ‖v z‖ * ‖w z.2‖) 2 (slab T) :=
    ⟨hv.norm.mul hw.1.comp_snd.norm,(fixed_two hv hw).trans_lt (ENNReal.mul_lt_top hQ hw.2)⟩
  have he := two_product (f := triple v u (fixed w)) ((hv.norm.mul hu.1.norm).mul hw.1.comp_snd.norm)
    hm hu (.of_forall fun z => by
      rw [Real.norm_of_nonneg (triple_nonneg ..),Real.norm_of_nonneg (by positivity)]
      exact (mul_right_comm _ _ _).le)
  exact ⟨he.1,he.2.trans ((mul_le_mul_left (fixed_two hv hw) _).trans_eq (mul_right_comm _ _ _))⟩

variable {K : ℝ} {b : ℝ → ℝ}

theorem product_fixed_low (_hu : MemLp u 2 (slab T)) (_hw : MemLp w 2 volume)
    (hb : ∀ᵐ x ∂volume, ‖w x‖ ≤ K) :
    eLpNorm (fun z => ‖u z‖ * ‖w z.2‖) 2 (slab T) ≤
      ENNReal.ofReal K * eLpNorm u 2 (slab T) := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := time T)).ae hb] with z hz
  rw [Real.norm_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

theorem product_slab_low (hu : MemLp u 2 (slab T)) (hw : MemLp w 2 volume)
    (hk : 0 ≤ K) (hb : MemLp b 2 (time T))
    (hl : ∀ᵐ t ∂time T, ∀ᵐ x ∂volume, ‖u (t,x)‖ ≤ K * b t) :
    eLpNorm (fun z => ‖u z‖ * ‖w z.2‖) 2 (slab T) ≤
      ENNReal.ofReal K * eLpNorm b 2 (time T) * eLpNorm w 2 volume := by
  rw [← tx_two (u := fun z => ‖u z‖ * ‖w z.2‖) (hu.1.norm.mul hw.1.comp_snd.norm),tx,mul_right_comm]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hb.1 ?_
  filter_upwards [hl] with t ht
  rw [enorm_eq_self,mul_right_comm,← ofReal_norm,← ENNReal.ofReal_mul hk]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _
  filter_upwards [ht] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (hx.trans
    (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hk)) (norm_nonneg _)

theorem triple_gradient (hv : MemLp v 2 (slab T)) (hu : MemLp u 2 (slab T))
    (hw : MemLp w 2 volume) {B : ℝ≥0∞}
    (hB : B < ⊤) (he : eLpNorm (fun z => ‖u z‖ * ‖w z.2‖) 2 (slab T) ≤ B) :
    Integrable (triple v u (fixed w)) (slab T) ∧
      eLpNorm (triple v u (fixed w)) 1 (slab T) ≤ eLpNorm v 2 (slab T) * B := by
  have hm : MemLp (fun z => ‖u z‖ * ‖w z.2‖) 2 (slab T) :=
    ⟨hu.1.norm.mul hw.1.comp_snd.norm,he.trans_lt hB⟩
  have h := two_product (f := triple v u (fixed w)) ((hv.1.norm.mul hu.1.norm).mul hw.1.comp_snd.norm)
    hv hm (.of_forall fun z => by
      rw [Real.norm_of_nonneg (triple_nonneg ..),Real.norm_of_nonneg (by positivity)]
      exact (mul_assoc _ _ _).le)
  exact ⟨h.1,h.2.trans (mul_le_mul_right he _)⟩

end Curvature.Sharp.SingleBlock
