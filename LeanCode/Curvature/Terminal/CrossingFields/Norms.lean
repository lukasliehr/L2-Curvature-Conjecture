import Curvature.Coulomb.Restart.Overlap.OldFrame
import Curvature.Strategy.PrefixAlignment.FrameRows
import Curvature.Terminal.CrossingFields.Entries

/-!
# The connection norms of an old frame on every leaf

For Lemma `st:fd198-2:crossing-fields`. By skew symmetry of the lowered matrices and of their
derivatives the arrays of all entries are `√2` times as long as those of the independent pairs. The
essential suprema in (B3) and (B4) bound the continuous lengths on every leaf, the caps included.
Hence `‖A(t)‖₂ + ‖dA(t)‖₂ ≤ √2 m` and `‖A₀(t)‖₄ ≤ √2 m` for the setting of the old frame.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.CrossingFields

open Bel (ChartPoint)
open Connection (Mat lower sign)
open Connection.Temporal (SlabFrame shapeTrace)
open Coulomb (differential length length_differential_frame)
open Coulomb.Overlap (prior)
open Coulomb.Restart (Triple derivative_entry spatialArray triple_sq)
open Elliptic.ReferenceChart (Pair)
open Harmonic (X volumeMeasure)
open Optical
open Optical.AngularGeometry.NormalSlab (slice_deriv)
open Optical.Lapse (Framed slab)
open Optical.Lapse.Framed (len sum_pairs)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval hiding slice_deriv
open ProductSlab (slice_level)
open Strategy.Provisional (conn_lowered)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "I" => 𝓘(ℝ, X)

section Algebra

theorem raise_lower (M : Mat) (α β : Fin 4) : M α β = sign α * lower M α β := by
  rw [lower,Matrix.of_apply,← mul_assoc,Connection.sign_mul,one_mul]

/-- An array with skew lowered entries counts every independent pair twice. -/
theorem triple_double {W : Triple} {F : Fin 3 → Fin 4 → Fin 4 → ℝ}
    (h : ∀ i α β, W (i,α,β) = sign α * F i α β) (hF : ∀ i α β, F i α β = -F i β α) :
    ‖W‖ ^ 2 = 2 * ∑ a : Fin 3 × Pair, F a.1 a.2.val.1 a.2.val.2 ^ 2 := by
  have hs (i : Fin 3) (α β : Fin 4) : W (i,α,β) ^ 2 = F i α β ^ 2 := by
    rw [h,mul_pow,sq (sign α),Connection.sign_mul,one_mul]
  rw [triple_sq,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_pairs (F i) (hF i),Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => hs i α β

theorem mat_double {M : Mat} (h : ∀ α β, lower M α β = -lower M β α) :
    ‖M‖ ^ 2 = 2 * ∑ a : Pair, lower M a.val.1 a.val.2 ^ 2 := by
  rw [Curvature.frobenius_norm_sq,← sum_pairs (fun α β => lower M α β) h,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [raise_lower M α β,mul_pow,sq (sign α),Connection.sign_mul,one_mul]

end Algebra

section Leaves

variable {s T r : ℝ} {hsT : s < T} {Q : SlabMetric (prior hsT)} {E : Fin 3 → Event → X}
    {B : Framed r} (H : Agrees Q E B) (h : SlabFrame Q E)
    (hm : ∀ p ∈ Q.slab, shapeTrace Q p = 0) {ρ : prior hsT} (hρ : ρ.val < r) (x : X)
include H hρ

theorem setting_conn (γ α β : Fin 4) :
    lower ((h.setting hm).A γ (slice ρ x)) α β = B.conn γ α β (ρ.val,x) :=
  (entry_setting h hm (slice ρ x) γ α β).trans (H.entry ⟨ρ.property.1,hρ⟩ γ α β)

theorem array_entry (i : Fin 3) (α β : Fin 4) :
    spatialArray (h.setting hm) (slice ρ) x (i,α,β) = sign α * B.conn i.succ α β (ρ.val,x) :=
  (raise_lower _ α β).trans (congrArg (sign α * ·) (setting_conn H h hm hρ x i.succ α β))

/-- `|A|` is `√2` times the length of the array of the independent entries. -/
theorem array_length : ‖spatialArray (h.setting hm) (slice ρ) x‖ = √2 * len B.pairs (ρ.val,x) := by
  have hz := H.mem (z := (ρ.val,x)) ⟨ρ.property.1,hρ⟩
  have h₁ := triple_double (W := spatialArray (h.setting hm) (slice ρ) x)
    (F := fun i α β => B.conn i.succ α β (ρ.val,x)) (array_entry H h hm hρ x)
    fun i => B.conn_skew hz i.succ
  rw [← Real.sqrt_sq (norm_nonneg _),h₁,Real.sqrt_mul zero_le_two]
  rfl

theorem temporal_length :
    ‖(h.setting hm).temporalA (slice ρ x)‖ = √2 * len B.pairs₀ (ρ.val,x) := by
  have hz := H.mem (z := (ρ.val,x)) ⟨ρ.property.1,hρ⟩
  have he := setting_conn H h hm hρ x 0
  have h₁ := mat_double (M := (h.setting hm).A 0 (slice ρ x)) fun α β => by
    rw [he,he]
    exact B.conn_skew hz 0 α β
  simp only [he] at h₁
  change ‖(h.setting hm).A 0 (slice ρ x)‖ = _
  rw [← Real.sqrt_sq (norm_nonneg _),h₁,Real.sqrt_mul zero_le_two]
  rfl

theorem array_derivative (v : X) (i : Fin 3) (α β : Fin 4) :
    mvfderiv I (spatialArray (h.setting hm) (slice ρ)) x v (i,α,β) =
      sign α * fderivWithin ℝ (B.conn i.succ α β) (slab r) (ρ.val,x) ((0:ℝ),v) := by
  have hz := H.mem (z := (ρ.val,x)) ⟨ρ.property.1,hρ⟩
  rw [← derivative_entry (h.setting hm) (slice_level ρ)]
  have he : (fun q => (h.setting hm).spatialA i (slice ρ q) α β) =
      fun q => sign α * B.conn i.succ α β (ρ.val,q) :=
    funext fun q => array_entry H h hm hρ q i α β
  rw [he]
  have hd := (slice_deriv (J := B.times) hz.1
    ((B.conn_smooth i.succ α β).differentiableOn (by simp) _ hz)).const_mul (sign α)
  change (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,ℝ) (fun q : X => sign α * B.conn i.succ α β (ρ.val,q)) x :
    X →L[ℝ] ℝ) v = _
  rw [mfderiv_eq_fderiv,hd.fderiv]
  rfl

/-- `|dA|` is `√2` times the length of the spatial derivatives of the independent entries. -/
theorem differential_length :
    length (Coulomb.Leaf.riemannian Q ρ) (differential (spatialArray (h.setting hm) (slice ρ))) x =
      √2 * len (B.d B.pairs) (ρ.val,x) := by
  have hz := H.mem (z := (ρ.val,x)) ⟨ρ.property.1,hρ⟩
  have h₁ (k : Fin 3) : ‖mvfderiv I (spatialArray (h.setting hm) (slice ρ)) x
      ((h.leaf ρ).basis x k)‖ ^ 2 = 2 * ∑ a : Fin 3 × Pair, B.d B.pairs (k,a) (ρ.val,x) ^ 2 := by
    have hk : ((0:ℝ),(h.leaf ρ).basis x k) = B.e k.succ (ρ.val,x) := by
      rw [(h.leaf ρ).basis_apply]
      exact Prod.ext (B.spatial_time hz k).symm (H.frame k ⟨⟨ρ.property.1,hρ⟩,mem_univ _⟩)
    refine triple_double (F := fun i α β =>
      fderivWithin ℝ (B.conn i.succ α β) (slab r) (ρ.val,x) (B.e k.succ (ρ.val,x)))
      (fun i α β => ?_) fun i =>
        ((conn_lowered B i.succ).deriv B (B.e_smooth k.succ)).skew (ρ.val,x) hz
    exact (array_derivative H h hm hρ x _ i α β).trans (congrArg (fun w : ChartPoint =>
      sign α * fderivWithin ℝ (B.conn i.succ α β) (slab r) (ρ.val,x) w) hk)
  rw [length_differential_frame (Coulomb.Leaf.riemannian Q ρ) ((h.leaf ρ).ortho x)]
  simp only [h₁]
  rw [← Finset.mul_sum,Real.sqrt_mul zero_le_two]
  refine congrArg (fun y => √2 * √y) ?_
  exact (Fintype.sum_prod_type fun a : Fin 3 × Fin 3 × Pair =>
    B.d B.pairs a (ρ.val,x) ^ 2).symm

end Leaves

section Slices

variable {s T r : ℝ} {hsT : s < T} {Q : SlabMetric (prior hsT)} {E : Fin 3 → Event → X}
    {B : Framed r} (H : Agrees Q E B) {ρ : prior hsT} (hρ : ρ.val < r)
include H hρ

/-- The leaf measures agree. -/
theorem leaf_measure : volumeMeasure (Coulomb.Leaf.riemannian Q ρ) = B.leaf ρ.val := by
  have hz : ρ.val ∈ Icc 0 r := ⟨H.nonneg.trans ρ.property.1,hρ.le⟩
  have key : ∀ {g g' : BilinearField I X} (hg : IsRiemannian I g) (hg' : IsRiemannian I g'),
      g = g' → volumeMeasure hg = volumeMeasure hg' := by
    rintro _ _ _ _ rfl
    rfl
  rw [B.leaf_volume hz]
  exact key _ _ (funext fun x => H.metric ⟨⟨ρ.property.1,hρ⟩,mem_univ (ρ.val,x).2⟩)

variable {m : ℝ} (hb : B.ConnectionBounds m) (h : SlabFrame Q E)
    (hm : ∀ p ∈ Q.slab, shapeTrace Q p = 0)
include hb

/-- **The spatial bound on every leaf.** -/
theorem spatial_slice :
    eLpNorm (spatialArray (h.setting hm) (slice ρ)) 2
        (volumeMeasure (Coulomb.Leaf.riemannian Q ρ)) +
      eLpNorm (length (Coulomb.Leaf.riemannian Q ρ)
        (differential (spatialArray (h.setting hm) (slice ρ)))) 2
          (volumeMeasure (Coulomb.Leaf.riemannian Q ρ)) ≤ ENNReal.ofReal (√2 * m) := by
  have ht : ρ.val ∈ Icc 0 r := ⟨H.nonneg.trans ρ.property.1,hρ.le⟩
  have h2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have h₁ : eLpNorm (spatialArray (h.setting hm) (slice ρ)) 2 (B.leaf ρ.val) =
      ENNReal.ofReal √2 * B.leafNorm ρ.val 2 B.pairs := by
    rw [← eLpNorm_norm]
    refine (congrArg (fun f => eLpNorm f 2 (B.leaf ρ.val))
      (funext (array_length H h hm hρ))).trans ?_
    refine (eLpNorm_const_smul √2 _ _ _).trans ?_
    rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _)]
    rfl
  have h₂ : eLpNorm (length (Coulomb.Leaf.riemannian Q ρ)
      (differential (spatialArray (h.setting hm) (slice ρ)))) 2 (B.leaf ρ.val) =
      ENNReal.ofReal √2 * B.leafNorm ρ.val 2 (B.d B.pairs) := by
    refine (congrArg (fun f => eLpNorm f 2 (B.leaf ρ.val))
      (funext (differential_length H h hm hρ))).trans ?_
    refine (eLpNorm_const_smul √2 _ _ _).trans ?_
    rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _)]
    rfl
  have h₃ : B.leafNorm ρ.val 2 B.pairs ≤ B.mixed ⊤ 2 B.pairs := by
    have := B.leaf_bound (U := B.pairs) (p := 2) (fun a => (B.pairs_smooth a).continuousOn)
      one_le_two ht
    rwa [h2] at this
  have h₄ : B.leafNorm ρ.val 2 (B.d B.pairs) ≤ B.mixed ⊤ 2 (B.full B.pairs) := by
    have h₅ : B.leafNorm ρ.val 2 (B.d B.pairs) ≤ B.leafNorm ρ.val 2 (B.full B.pairs) := by
      refine eLpNorm_mono_real fun x => ?_
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fin.sum_univ_succ (n := 3)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have := B.leaf_bound (U := B.full B.pairs) (p := 2)
      (fun a => (B.full_smooth B.pairs_smooth a).continuousOn) one_le_two ht
    rw [h2] at this
    exact h₅.trans this
  rw [leaf_measure H hρ,h₁,h₂,← mul_add,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact mul_le_mul_right ((add_le_add h₃ h₄).trans hb.spatial) _

/-- **The temporal bound on every leaf.** -/
theorem temporal_slice :
    eLpNorm (fun y : X => (h.setting hm).temporalA (slice ρ y)) 4
      (volumeMeasure (Coulomb.Leaf.riemannian Q ρ)) ≤ ENNReal.ofReal (√2 * m) := by
  have ht : ρ.val ∈ Icc 0 r := ⟨H.nonneg.trans ρ.property.1,hρ.le⟩
  have h4 : ENNReal.ofReal 4 = 4 := ENNReal.ofReal_ofNat 4
  have h₁ : eLpNorm (fun y : X => (h.setting hm).temporalA (slice ρ y)) 4 (B.leaf ρ.val) =
      ENNReal.ofReal √2 * B.leafNorm ρ.val 4 B.pairs₀ := by
    rw [← eLpNorm_norm]
    refine (congrArg (fun f => eLpNorm f 4 (B.leaf ρ.val))
      (funext (temporal_length H h hm hρ))).trans ?_
    refine (eLpNorm_const_smul √2 _ _ _).trans ?_
    rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _)]
    rfl
  have h₂ := B.leaf_bound (U := B.pairs₀) (p := 4) (fun a => (B.pairs₀_smooth a).continuousOn)
    (by norm_num) ht
  rw [h4] at h₂
  rw [leaf_measure H hρ,h₁,ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact mul_le_mul_right (h₂.trans (le_self_add.trans hb.temporal)) _

end Slices

end Curvature.Terminal.CrossingFields
