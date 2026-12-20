import Curvature.Extension.Radial.RightInverse.Source
import Curvature.Extension.Radial.Gain
import Curvature.Sobolev.ComplexTests

/-!
# Real weighted convolution as an operator of Hilbert classes

For `sc:ce-radial:first-order`, transfer the complex scalar estimate to
real functions by the real-linear isometric inclusion and the real-part
projection. The weight identity is exact in every slot. We prove
linearity only after passing to almost-everywhere classes.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Radial

open Weighted Classical

def realConvolve (K f : X → ℝ) (x : X) := ∫ y, K (x - y) * f y

namespace RealGain

variable {K : X → ℝ} {d : ℕ}

def embed (f : X → ℝ) (x : X) : ℂ := f x

theorem embed_convolve (K f : X → ℝ) :
    convolve (embed K) (embed f) = embed (realConvolve K f) := by
  funext x
  rw [convolve, ← integral_sub_left_eq_self _ volume x]
  simp only [embed, sub_sub_cancel, ← Complex.ofReal_mul, integral_complex_ofReal, realConvolve]

theorem embed_weight (f : X → ℝ) (x : X) :
    p x • embed f x = ((p x • f x : ℝ) : ℂ) := by
  simp [embed, Complex.real_smul]

theorem embed_mem (u : Z ℝ) : MemLp (fun x => p x • embed u.repr x) 2 volume := by
  simp_rw [embed_weight]
  exact (zMem u).ofReal

theorem embed_norm (u : Z ℝ) :
    eLpNorm (fun x => p x • embed u.repr x) 2 volume = ENNReal.ofReal ‖u‖ := by
  rw [zNorm]
  exact eLpNorm_congr_norm_ae (.of_forall fun x => by rw [embed_weight, Complex.norm_real])

theorem integrable (h : WeightedGain d (embed K)) (u : Z ℝ) :
    ∀ᵐ x ∂volume, Integrable (fun y => K (x - y) * u.repr y) := by
  obtain ⟨_, _, h⟩ := h
  filter_upwards [(h (embed_mem u)).1] with x hx
  simpa only [Function.comp_def, Complex.reCLM_apply, embed, ← Complex.ofReal_mul, Complex.ofReal_re] using!
    Complex.reCLM.integrable_comp hx

theorem multiplier_eq (d : ℕ) (a : Index) (x : X) :
    Curvature.Extension.Classical.multiplier ((d : ℝ) - 5 / 2) a x = p x ^ (1 - (d : ℝ) + (∑ j, a j : ℕ)) := by
  unfold Curvature.Extension.Classical.multiplier exponent degree
  congr 1
  ring

private theorem slot_local {a : Index} {ν : ℝ} {v : X → ℝ}
    (hm : MemLp (fun x => Curvature.Extension.Classical.multiplier ν a x • v x) 2 volume) : LocalL2 ⊤ v := by
  have hl : LocalL2 ⊤ (fun x => Curvature.Extension.Classical.multiplier ν a x • v x) := fun K _ _ => hm.restrict K
  have h := hl.smul_continuous ((continuous_multiplier ν a).inv₀
    (fun x => (multiplier_pos ν a x).ne')).continuousOn
  exact h.congr (.of_forall fun x => inv_smul_smul₀ (multiplier_pos ν a x).ne' (v x))

private theorem slot {a : Index} {f : X → ℝ} {g : X → ℂ} {M : ℝ≥0∞}
    (hw : Sobolev.HasWeakPartial ⊤ a (convolve (embed K) (embed f)) g)
    (hm : MemLp (fun x => (p x ^ (1 - (d : ℝ) + (∑ j, a j : ℕ))) • g x) 2 volume)
    (hb : eLpNorm (fun x => (p x ^ (1 - (d : ℝ) + (∑ j, a j : ℕ))) • g x) 2 volume ≤ M) :
    LocalL2 ⊤ (derivative ⊤ a (realConvolve K f)) ∧
    Sobolev.HasWeakPartial ⊤ a (realConvolve K f) (derivative ⊤ a (realConvolve K f)) ∧
    termNorm ⊤ ((d : ℝ) - 5 / 2) a (realConvolve K f) ≤ M := by
  rw [embed_convolve] at hw
  have hv : Sobolev.HasWeakPartial ⊤ a (realConvolve K f) (Complex.reCLM ∘ g) :=
    Sobolev.HasWeakDeriv.postcomp hw Complex.reCLM
  have he := derivative_unique hv
  let W := fun x => (p x ^ (1 - (d : ℝ) + (∑ j, a j : ℕ))) • g x
  let U := fun x => Curvature.Extension.Classical.multiplier ((d : ℝ) - 5 / 2) a x • (Complex.reCLM ∘ g) x
  have hu : U = Complex.reCLM ∘ W := by
    funext x
    simp only [U, W, Function.comp_apply, map_smul, multiplier_eq]
  have hU : MemLp U 2 volume := hu.symm ▸ hm.continuousLinearMap_comp Complex.reCLM
  refine ⟨(slot_local hU).congr he.symm, derivative_spec hv, ?_⟩
  have ht : term ⊤ ((d : ℝ) - 5 / 2) a (realConvolve K f) =ᵐ[vol ⊤] U := by
    filter_upwards [he] with x hx
    rw [term, hx]
  rw [termNorm, eLpNorm_congr_ae ht, volume_top, hu]
  exact (eLpNorm_mono (g := W) fun x => Complex.abs_re_le_norm (W x)).trans hb

theorem estimate (h : WeightedGain d (embed K)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : Z ℝ,
      Mem ⊤ d ((d : ℝ) - 5 / 2) (realConvolve K u.repr) ∧
      orderedNorm ⊤ d ((d : ℝ) - 5 / 2) (realConvolve K u.repr) ≤
        ENNReal.ofReal (B * ‖u‖) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨Real.sqrt d.factorial * (Fintype.card (JetIndex d) * C), by positivity, fun u => ?_⟩
  let v := realConvolve K u.repr
  let ν := (d : ℝ) - 5 / 2
  have hs (a : JetIndex d) :
      LocalL2 ⊤ (derivative ⊤ a.val v) ∧
      Sobolev.HasWeakPartial ⊤ a.val v (derivative ⊤ a.val v) ∧
      termNorm ⊤ ν a.val v ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
    obtain ⟨g, hw, hm, hb, _⟩ := (h (embed_mem u)).2 a.val (mem_indices.mp a.property)
    rw [embed_norm] at hb
    exact slot hw hm hb
  have hv : LocalSobolev ⊤ d v := by
    refine ⟨?_, fun a => ⟨_, (hs a).1, (hs a).2.1⟩⟩
    simpa only [zeroIndex_val, derivative_zero] using (hs (zeroIndex d)).1
  have hu := Finset.sum_le_card_nsmul Finset.univ (fun a : JetIndex d =>
    termNorm ⊤ ν a.val v) _ (fun a _ => (hs a).2.2)
  rw [Finset.card_univ, nsmul_eq_mul] at hu
  have he := (ordered_comparison ⊤ d ν v).2.trans
    (mul_le_mul_right ((sum_comparison ⊤ d ν v).1.trans hu) _)
  have he' : orderedNorm ⊤ d ν v ≤ ENNReal.ofReal
      (Real.sqrt d.factorial * (Fintype.card (JetIndex d) * C) * ‖u‖) := by
    simpa only [ENNReal.ofReal_mul (show 0 ≤ Real.sqrt d.factorial *
      (Fintype.card (JetIndex d) * C) by positivity), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_mul hC, mul_assoc] using he
  exact ⟨⟨hv, ordered_finite_iff.mp (he'.trans_lt ENNReal.ofReal_lt_top)⟩, he'⟩

def value (h : WeightedGain d (embed K)) (u : Z ℝ) :
    Ordered ℝ d ((d : ℝ) - 5 / 2) :=
  ((estimate h).choose_spec.2 u).1.toSpace (orderedLayout d)

theorem value_repr (h : WeightedGain d (embed K)) (u : Z ℝ) :
    (value h u).repr =ᵐ[vol ⊤] realConvolve K u.repr :=
  ((estimate h).choose_spec.2 u).1.repr_toSpace _

theorem value_bound (h : WeightedGain d (embed K)) (u : Z ℝ) :
    ‖value h u‖ ≤ (estimate h).choose * ‖u‖ := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (estimate h).choose_spec.1 (norm_nonneg _))).mp
  exact (((estimate h).choose_spec.2 u).1.ordered_norm).trans_le
    ((estimate h).choose_spec.2 u).2

theorem convolve_congr {f g : X → ℝ} (he : f =ᵐ[vol ⊤] g) (K : X → ℝ) :
    realConvolve K f = realConvolve K g := by
  rw [volume_top] at he
  funext x
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

def operator (h : WeightedGain d (embed K)) :
    Z ℝ →L[ℝ] Ordered ℝ d ((d : ℝ) - 5 / 2) := by
  let L : Z ℝ →ₗ[ℝ] Ordered ℝ d ((d : ℝ) - 5 / 2) :=
    { toFun := value h
      map_add' := by
        intro u v
        apply Space.ext
        refine (value_repr h _).trans (EventuallyEq.trans ?_
          (Space.repr_add (value h u) (value h v)).symm)
        rw [convolve_congr (Space.repr_add u v)]
        filter_upwards [value_repr h u, value_repr h v, ae_restrict_of_ae (integrable h u),
          ae_restrict_of_ae (integrable h v)] with x hu hv h₁ h₂
        rw [Pi.add_apply, hu, hv]
        simp only [realConvolve, Pi.add_apply, mul_add, integral_add h₁ h₂]
      map_smul' := by
        intro c u
        rw [RingHom.id_apply]
        apply Space.ext
        refine (value_repr h _).trans (EventuallyEq.trans ?_ (Space.repr_smul c (value h u)).symm)
        rw [convolve_congr (Space.repr_smul c u)]
        filter_upwards [value_repr h u] with x hx
        rw [Pi.smul_apply, hx]
        simp only [realConvolve, Pi.smul_apply, mul_smul_comm, integral_smul] }
  exact L.mkContinuous (estimate h).choose (value_bound h)

theorem operator_repr (h : WeightedGain d (embed K)) (u : Z ℝ) :
    (operator h u).repr =ᵐ[volume] fun x => ∫ y, K (x - y) * u.repr y :=
  (value_repr h u).filter_mono (ae_mono (show (volume : Measure X) ≤ vol ⊤ by rw [volume_top]))

end RealGain
end Curvature.Extension.Radial
