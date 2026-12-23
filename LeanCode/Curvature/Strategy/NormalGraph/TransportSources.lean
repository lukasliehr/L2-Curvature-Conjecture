import Curvature.Optical.Lapse.Bounds.Norms
import Curvature.ReferenceLapse.Low.Hessian
import Curvature.Strategy.NormalGraph.LabelFields
import Curvature.Strategy.NormalGraph.LapseEnergy

/-!
# Slice source bounds from the adapted connection

Lemma `st:fd039-1:transport-sources`. The spatial frame derivatives of the lapse are entries of the
temporal connection, so `|dn| ≤ |A₀|` for `n ≤ 1`. The lapse equation and the normalization give
`‖dn‖₂ ≤ ‖k‖₂`, and interpolation with the fourth norm gives the third norm. Every bound holds on
every leaf, at the caps too.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Harmonic (X volumeMeasure)
open MetricWeights (Comparable)
open NormalLapse.Product (G n)
open Optical.Lapse.Labels (framed)
open Tensor (ofFormField covariantDerivative)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u
variable (S : Slab.{u}) {F : ℝ × X → S.M} (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)

/-- The spatial frame derivatives of the lapse are entries of the temporal connection. -/
theorem lapse_entry (i : Fin 3) (p : S.M) : S.d i.succ S.n p = -(S.n p * S.conn 0 0 i.succ p) := by
  rw [(S.conn_lapse i p).2,mul_neg,neg_neg,mul_inv_cancel_left₀ (S.n_pos p).ne']

/-- The differential of a smooth scalar on a level, in the adapted frame. -/
theorem differential_level {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold 𝓘(ℝ,X) ∞ N] {s : ℝ} {j : N → S.M} (L : Connection.Level A₄ S₃ S.t s j)
    {f : S.M → ℝ} (hf : SmoothScalar A₄ f) (x : N) :
    (S.setting.spatial L).differentialNorm (fun q => f (j q)) x =
      DivCurl.arrayNorm fun i : Fin 3 => S.d i.succ f (j x) := by
  refine (sq_eq_sq₀ (IsRiemannian.differentialNorm_nonneg _ _ _)
    (DivCurl.arrayNorm_nonneg _)).mp ?_
  rw [DivCurl.differentialNorm_sq (S.setting.spatial L) _
    ⟨S.setting.leafFrame L x,fun i k => S.setting.leafFrame_orthonormal L x i k⟩,
    DivCurl.arrayNorm_sq]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  change (show ℝ from mfderiv S₃ 𝓘(ℝ) (fun q => f (j q)) x (S.setting.leafFrame L x i)) = _
  rw [S.setting.leafFrame_apply L,S.d_apply]
  have h₁ := mfderiv_comp_apply x (hf.mdifferentiable (j x))
    (L.smooth.mdifferentiable (by simp) x) (S.setting.leafE S₃ j i x)
  exact h₁.trans (congrArg (mvfderiv A₄ f (j x)) (S.setting.push_leafE L i x))

/-- The slice norms of the differential of the lapse agree on the leaf and in the labels. -/
theorem lapse_norm_leaf (q : ℝ≥0∞) (s : S.J) :
    eLpNorm ((S.riemannian s).differentialNorm fun z : S.Leaf s => S.n z.val) q (S.μ s) =
      eLpNorm ((P.slice_metric s.property).differentialNorm (n A₄ S.g S.t F s)) q
        (volumeMeasure (P.slice_metric s.property)) := by
  let f (p : S.M) := DivCurl.arrayNorm fun i : Fin 3 => S.d i.succ S.n p
  have h₁ : (S.riemannian s).differentialNorm (fun z : S.Leaf s => S.n z.val) =
      fun z => f z.val :=
    funext fun z => differential_level S (S.maximal.connection_level s) S.n_smooth z
  have h₂ : (P.slice_metric s.property).differentialNorm (n A₄ S.g S.t F s) =
      fun x => f (F (s,x)) :=
    funext fun x => differential_level S (label_level P s) S.n_smooth x
  rw [h₁,h₂,label_slice S P q f s,S.slice_eq]

/-- For a lapse at most one its differential on a leaf is at most the temporal connection. -/
theorem lapse_differential_le (s : S.J) (x : X) (h : n A₄ S.g S.t F s x ≤ 1) :
    (P.slice_metric s.property).differentialNorm (n A₄ S.g S.t F s) x ≤ S.len S.A₀ (F (s,x)) := by
  refine (differential_level S (label_level P s) S.n_smooth x).trans_le ?_
  have hn₀ : 0 < S.n (F (s,x)) := S.n_pos _
  have hn₁ : S.n (F (s,x)) ≤ 1 := h
  let φ (i : Fin 3) : Pair := ⟨(0,i.succ),Fin.succ_pos i⟩
  have hφ : Function.Injective φ := fun i k hik =>
    Fin.succ_injective _ (congrArg (fun c : Pair => c.val.2) hik)
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)).trans
    (Optical.Lapse.arrayNorm_injective hφ fun a => S.A₀ a (F (s,x)))
  change S.d i.succ S.n _ ^ 2 ≤ S.conn 0 0 i.succ _ ^ 2
  rw [lapse_entry,neg_sq,mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hn₀.le hn₁)

include P in
/-- The lapse in the labels tends to one at infinity on every leaf. -/
theorem lapse_limit (s : S.J) : Tendsto (n A₄ S.g S.t F s) (cocompact X) (𝓝 1) := by
  let d := ((parametrization P).diffeo S.maximal.space s).toHomeomorph
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨K,hK,h⟩ := (S.maximal.level s).normalized ε hε
  filter_upwards [(hK.image d.symm.continuous).compl_mem_cocompact] with x hx
  exact h (d x) fun hm => hx ⟨d x,hm,d.symm_apply_apply x⟩

/-- The second form in the labels is a smooth tensor field. -/
theorem second_regular {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Basis ι ℝ X) (s : S.J) :
    Tensor.RegularOn c ∞ (ofFormField (P.second s)) univ := by
  have hk : ContDiff ℝ ∞ fun x : X => coeff P.second (s,x) := contDiffOn_univ.mp
    ((second_path S P).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun x _ => ⟨s.property,mem_univ x⟩)
  refine (Tensor.regularOn_ofFormField_iff c).mpr
    ((Atlas.smoothEntries_iff_preferred c).mpr fun p => ?_)
  have h : Atlas.coefficients (chartAt X p) (P.second s) = fun x => coeff P.second (s,x) :=
    funext fun x => congrFun (local_refl P.second p) (s,x)
  rw [h]
  exact hk.contDiffAt

/-- The lapse energy on a leaf in the labels is at most the norm of the second form. -/
theorem lapse_energy_label (hn : ∀ (s : S.J) x, n A₄ S.g S.t F s x ≤ 1) (s : S.J)
    (h₂ : eLpNorm (fun x => (P.slice_metric s.property).tensorNorm (ofFormField (P.second s) x)) 2
      (volumeMeasure (P.slice_metric s.property)) < ⊤) :
    eLpNorm ((P.slice_metric s.property).differentialNorm (n A₄ S.g S.t F s)) 2
        (volumeMeasure (P.slice_metric s.property)) ≤
      eLpNorm (fun x => (P.slice_metric s.property).tensorNorm (ofFormField (P.second s) x)) 2
        (volumeMeasure (P.slice_metric s.property)) := by
  refine lapse_energy (P.slice_metric s.property) (second_regular S P _ s) h₂
    (P.lapse_smooth s.property) (fun x => ⟨S.n_pos _,hn s x⟩) (lapse_limit S P s) fun x => ?_
  rw [P.lapse_equation S.maximal.vacuum (product_maximal S.maximal P) s.property,mul_comm]
  rfl

/-- **Lemma** `st:fd039-1:transport-sources`. The slab `S` lies over `[0,τ]` with an adapted frame
and `P` is a normal product with labels in `ℝ³`. The second form, its Levi-Civita derivative and
the differential of the lapse are those of the metric `g(s)` in the labels, with the volume of
`g(s)`. The restriction `τ ≤ 1` is not used. -/
theorem transport_sources {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Basis ι ℝ X) {Q m : ℝ}
    (hQ : 1 ≤ Q) (hc : ∀ s : S.J, Comparable (G A₄ S.g F s) Q)
    (hn : ∀ (s : S.J) x, n A₄ S.g S.t F s x ≤ 1) (hm : m ≤ 1)
    (hb : (framed P S.setting).ConnectionBounds m) (s : S.J) :
    let hg := P.slice_metric s.property
    let κ := ofFormField (P.second s)
    let norm (q : ℝ≥0∞) (f : X → ℝ) := eLpNorm f q (volumeMeasure hg)
    let D := Sobolev.S₃ * Q ^ (3/2:ℝ)
    let K := 2 + (2 * √2 + 1) * D ^ (3/2:ℝ)
    norm 2 (fun x => hg.tensorNorm (κ x)) ≤ ENNReal.ofReal m ∧
    norm 2 (fun x => hg.tensorNorm (covariantDerivative c hg.toSmoothMetric κ x)) ≤
      ENNReal.ofReal (K * m) ∧
    norm 6 (fun x => hg.tensorNorm (κ x)) ≤ ENNReal.ofReal (D * m) ∧
    norm 3 (hg.differentialNorm (n A₄ S.g S.t F s)) ≤ ENNReal.ofReal (D ^ (1/2:ℝ) * m) := by
  intro hg κ norm D K
  obtain ⟨hm₀,hA,hA₀⟩ := (connection_bounds_iff S P).mp hb
  have hq : (0:ℝ) ≤ Q := zero_le_one.trans hQ
  have hD : 1 ≤ D := ReferenceLapse.one_le_sobolev hQ
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  obtain ⟨h₂,h₆,hd,-⟩ := low_norms S c P hQ hc ⟨hm₀,hm⟩ hA s
  have ha := le_self_add.trans hA
  have hb' := le_add_self.trans hA
  have h₂' : norm 2 (fun x => hg.tensorNorm (κ x)) ≤ ENNReal.ofReal m := h₂.trans ha
  refine ⟨h₂',hd.trans ((add_le_add hb' le_rfl).trans ?_),h₆.trans ?_,?_⟩
  · have hp : D ^ (3/2:ℝ) = Sobolev.S₃ ^ (3/2:ℝ) * Q ^ (9/4:ℝ) := by
      rw [Real.mul_rpow Sobolev.S₃_pos.le (Real.rpow_nonneg hq _),← Real.rpow_mul hq]
      norm_num
    have h₀ : 0 ≤ D ^ (3/2:ℝ) := Real.rpow_nonneg hD₀ _
    have h₁ : 0 ≤ 2 * √2 * D ^ (3/2:ℝ) := by positivity
    have h₃ : m ^ 2 ≤ m := by nlinarith only [hm₀,hm]
    rw [mul_assoc (2 * √2) (Sobolev.S₃ ^ (3/2:ℝ)),← hp,
      ← ENNReal.ofReal_add hm₀ (mul_nonneg h₁ (sq_nonneg m))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₄ := mul_le_mul_of_nonneg_left h₃ h₁
    have h₅ := mul_nonneg h₀ hm₀
    change _ ≤ (2 + (2 * √2 + 1) * D ^ (3/2:ℝ)) * m
    linarith only [h₄,h₅,hm₀]
  · rw [ENNReal.ofReal_mul hD₀]
    exact mul_le_mul_right hb' _
  · have hN : ContMDiff S₃ 𝓘(ℝ) 1 (n A₄ S.g S.t F s) :=
      (P.lapse_smooth s.property).of_le (by simp)
    have h₃ : norm 2 (hg.differentialNorm (n A₄ S.g S.t F s)) ≤ ENNReal.ofReal m :=
      (lapse_energy_label S P hn s (h₂'.trans_lt ENNReal.ofReal_lt_top)).trans h₂'
    have h₄ : norm 4 (hg.differentialNorm (n A₄ S.g S.t F s)) ≤ ENNReal.ofReal m := by
      have hC := S.len_continuous fun a => (S.A₀_smooth a).mdifferentiable.continuous
      refine le_trans (eLpNorm_mono_real (g := fun x => S.len S.A₀ (F (s,x))) fun x => ?_)
        ((label_slice S P 4 (S.len S.A₀) s).trans_le
          ((slice_le_mixed S hC 4 s).trans (le_self_add.trans hA₀)))
      rw [Real.norm_of_nonneg (hg.differentialNorm_nonneg _ _)]
      exact lapse_differential_le S P s x (hn s x)
    have h₅ : norm 3 (hg.differentialNorm (n A₄ S.g S.t F s)) ≤ ENNReal.ofReal m := by
      refine Optical.Lapse.eLpNorm_interpolate (hg.continuous_differentialNorm hN).measurable
        (θ := 2/3) ⟨by norm_num,by norm_num⟩ ?_ h₃ h₄
      rw [show (1:ℝ) - 2/3 = 1/3 by norm_num,← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_ofNat 4,
        ← ENNReal.ofReal_ofNat 3,← ENNReal.ofReal_div_of_pos two_pos,
        ← ENNReal.ofReal_div_of_pos four_pos,← ENNReal.ofReal_inv_of_pos three_pos,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    refine h₅.trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_mul_of_one_le_left hm₀ (Real.one_le_rpow hD (by norm_num))

end Curvature.Strategy.NormalGraph
