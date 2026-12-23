import Curvature.Coulomb.Data.AccelerationSource
import Curvature.Coulomb.Data.NormalFermi
import Curvature.Coulomb.Data.TimeFields
import Curvature.Measure.Holder
import Curvature.Optical.Lapse.Bounds.Lengths

/-!
# Time variation of the external derivative

Lemma `st:fd042-1:connection-variation`. The time derivative of the leaf Christoffel symbols is the
tensor `-(∇_u(nk)(v,·) + ∇_v(nk)(u,·) - ∇(nk)(u,v))`, since `ġ = -2nk`. The commutator of the dot
with the external derivative is therefore bounded by `3|∇(nk)||G|` at every point.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Function
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Optical
open Optical.NormalData (Event)
open Chart (christoffel)
open CoordinateDensity (form metric_on)
open DivCurl (arrayNorm arrayNorm_nonneg arrayNorm_add arrayNorm_reindex)
open Observer (OrthoFrame)
open Sequence.Bundle (frame frame_ortho length_nonneg)

local notation "I" => 𝓘(ℝ, X)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ}

section Arrays

variable {κ κ' : Type*} [Fintype κ] [Fintype κ']

theorem arrayNorm_mono {P Q : κ → ℝ} (h₀ : ∀ k, 0 ≤ P k) (h : ∀ k, P k ≤ Q k) :
    arrayNorm P ≤ arrayNorm Q :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (h₀ k) (h k) 2)

omit [InnerProductSpace ℝ V] in
/-- The triangle inequality for the square sum of vectors. -/
theorem arrayNorm_vectors (P Q : κ → V) :
    arrayNorm (fun k => ‖P k + Q k‖) ≤ arrayNorm (fun k => ‖P k‖) + arrayNorm fun k => ‖Q k‖ :=
  (arrayNorm_mono (fun _ => norm_nonneg _) fun k => norm_add_le (P k) (Q k)).trans
    (arrayNorm_add (fun k => ‖P k‖) fun k => ‖Q k‖)

/-- Contraction of a real array with an array of vectors. -/
theorem arrayNorm_combination (S : κ × κ' → ℝ) (v : κ' → V) :
    arrayNorm (fun k => ‖∑ a, S (k,a) • v a‖) ≤ arrayNorm S * arrayNorm fun a => ‖v a‖ := by
  have h := Lapse.arrayNorm_vector (fun q => |S q|) fun a => ‖v a‖
  have hS : arrayNorm (fun q => |S q|) = arrayNorm S := by simp only [arrayNorm,sq_abs]
  rw [hS] at h
  refine (arrayNorm_mono (fun _ => norm_nonneg _) fun k => ?_).trans h
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {p : M}

include hg in
theorem exists_ortho (p : M) : ∃ b : Basis (Fin 3) ℝ (TangentSpace I p),
    OrthoFrame (g p).toBilinForm b := by
  let e : Fin (finrank ℝ X) ≃ Fin 3 := finCongr (by simp)
  refine ⟨(frame hg p).reindex e,fun j k => ?_⟩
  rw [Basis.reindex_apply,Basis.reindex_apply,frame_ortho hg p]
  simp only [e.symm.injective.eq_iff]

variable {b : Basis (Fin 3) ℝ (TangentSpace I p)} (hb : OrthoFrame (g p).toBilinForm b)
include hb

theorem norms_one (U : Field M V 1) : length hg U p = arrayNorm fun j => ‖U p ![b j]‖ :=
  length_one hg hb U

theorem norms_two (U : Field M V 2) :
    length hg U p = arrayNorm fun q : Fin 3 × Fin 3 => ‖U p ![b q.1,b q.2]‖ := by
  rw [length_two hg hb U,arrayNorm,Fintype.sum_prod_type]

omit [IsManifold I ∞ M] in
/-- A one-form on a vector, expanded in an orthonormal basis. -/
theorem one_expand (U : Field M V 1) (v : TangentSpace I p) :
    U p ![v] = ∑ k, g p v (b k) • U p ![b k] := by
  let L := (MultilinearMap.ofSubsingleton ℝ (TangentSpace I p) V (0 : Fin 1)).symm (U p)
  have hL (w : TangentSpace I p) : U p ![w] = L w :=
    congrArg (U p) (funext fun k => by rw [Fin.fin_one_eq_zero k]; rfl)
  simp only [hL]
  conv_lhs => rw [← b.sum_repr v,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  exact congrArg (· • L (b k)) (hb.coord v k).symm

end Arrays

namespace Leaf

variable {J : Time.Domain} (P : SlabMetric J)

/-- The Christoffel tensor of `g(t)` in the fixed labels. -/
def symbols (t : ℝ) (x : X) : X →L[ℝ] X →L[ℝ] X := christoffel (fun y : X => P.h (t,y)) x

open Classical in
/-- The external covariant derivative on every leaf, and zero outside the time interval. -/
def covariant (G : ℝ → Field X V i) (t : ℝ) : Field X V (i+1) :=
  if ht : t ∈ J.carrier then cov (riemannian P ⟨t,ht⟩).toSmoothMetric (G t) else 0

theorem covariant_eq (G : ℝ → Field X V i) (r : J) :
    covariant P G r.val = cov (riemannian P r).toSmoothMetric (G r.val) := dif_pos r.property

variable (r : J) (x : X)

theorem symbols_pair (u v w : X) : P.h (r.val,x) (symbols P r.val x u v) w =
    (1/2:ℝ) * (fderiv ℝ (fun y : X => P.h (r.val,y)) x u v w +
      fderiv ℝ (fun y : X => P.h (r.val,y)) x v u w -
        fderiv ℝ (fun y : X => P.h (r.val,y)) x w u v) :=
  (metric_on (riemannian P r)).christoffel_lower (mem_univ x) u v w

/-- The derivative of `nk` on fixed vectors. -/
theorem nk_cov (u v w : X) : cov (riemannian P r).toSmoothMetric (nk P r) x ![u,v,w] =
    fderiv ℝ (fun y => P.n (r.val,y) * second P r y v w) x u -
      P.n (r.val,x) * second P r x (symbols P r.val x u v) w -
        P.n (r.val,x) * second P r x v (symbols P r.val x u w) := by
  refine (cov_cartesian (riemannian P r) (nk_smooth P r) x u ![v,w]).trans ?_
  rw [Fin.sum_univ_two,← sub_sub]
  rfl

/-- The spatial derivative of the metric has the time derivative `-2∂(nk)`. -/
theorem metric_space_time (u v w : X) :
    HasDerivWithinAt (fun s : ℝ => fderiv ℝ (fun y : X => P.h (s,y)) x u v w)
      (-2 * fderiv ℝ (fun y => P.n (r.val,y) * second P r y v w) x u) J.carrier r.val := by
  have hh : Slab.Smooth J.carrier fun z : Event => P.h z v w := fun z hz =>
    (P.smooth_h z hz).postcomp (a := fun b : Chart.Form X => b v w) hz isOpen_univ (mem_univ _)
      ((contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const).contDiffOn
  have h := (Slab.Germ.deriv_spatial (hh (r.val,x) (slab_mem P r x)) r.property
    (time_unique J _ r.property) (Eventually.of_forall fun y => metric_entry P r y v w)).clm_apply
      (hasDerivWithinAt_const r.val _ u)
  have he (s : ℝ) (hs : s ∈ J.carrier) :
      Parabolic.spatialDeriv (fun z : Event => P.h z v w) (s,x) u =
        fderiv ℝ (fun y : X => P.h (s,y)) x u v w := by
    have hd := ((P.smooth_h.spatial hs).differentiable (by simp) x).hasFDerivAt
    have h₁ := (hd.clm_apply (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)
    refine (DFunLike.congr_fun h₁.fderiv u).trans ?_
    simp
  refine (h.congr (fun s hs => (he s hs).symm) (he r.val r.property).symm).congr_deriv ?_
  simp only [map_zero,add_zero]
  have hn : (fun y : X => -(2 * P.n (r.val,y)) * second P r y v w) =
      fun y => (-2:ℝ) • (P.n (r.val,y) * second P r y v w) := funext fun y => by
    rw [smul_eq_mul]
    ring
  have hs : DifferentiableAt ℝ (fun y : X => P.n (r.val,y) * second P r y v w) x :=
    (((P.smooth_n.spatial r.property).mul (second_smooth P r v w)).differentiable (by simp)) x
  rw [hn,fderiv_fun_const_smul hs]
  rfl

/-- The coefficient `½(∂_u g(v,·) + ∂_v g(u,·) - ∂g(u,v))` of the Christoffel tensor. -/
private def lowered (u v : X) (d : X →L[ℝ] Chart.Form X) : X →L[ℝ] ℝ := Chart.koszul d u v

private theorem lowered_smooth (u v : X) : ContDiff ℝ ∞ (lowered u v) :=
  contDiff_clm_apply_iff.mpr fun w => by
    have h (a b c : X) : ContDiff ℝ ∞ fun d : X →L[ℝ] Chart.Form X => d a b c :=
      ((contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const).clm_apply contDiff_const
    exact contDiff_const.mul (((h u v w).add (h v u w)).sub (h w u v))

/-- The Christoffel tensor is smooth on the closed slab. -/
theorem symbols_smooth (u v : X) :
    Slab.Smooth J.carrier fun z : Event => symbols P z.1 z.2 u v := by
  intro z hz
  have ho : IsOpen {L : X →L[ℝ] X →L[ℝ] ℝ | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  have h := slab_pair P.smooth_h (f := P.h) (g := Parabolic.spatialDeriv P.h)
    fun z hz => (P.smooth_h z hz).spatial
  refine (h z hz).postcomp (a := fun p : Chart.Form X × (X →L[ℝ] Chart.Form X) =>
    p.1.inverse (lowered u v p.2)) hz (ho.preimage continuous_fst)
      (metric_invertible P ⟨z.1,hz.1⟩ z.2) fun p hp => ?_
  exact ((ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse hp).comp p
    contDiffAt_fst).contDiffWithinAt.clm_apply
      ((lowered_smooth u v).comp contDiff_snd).contDiffAt.contDiffWithinAt

/-- The time derivative of the Christoffel tensor on fixed vectors. -/
def symbolsDot (t : ℝ) (x u v : X) : X := derivWithin (fun s => symbols P s x u v) J.carrier t

theorem symbols_deriv (u v : X) : HasDerivWithinAt (fun s => symbols P s x u v)
    (symbolsDot P r.val x u v) J.carrier r.val := (symbols_smooth P u v).derivative r.property x

theorem symbols_symm (u v : X) : symbols P r.val x u v = symbols P r.val x v u :=
  (metric_on (riemannian P r)).christoffel_symm (mem_univ x) u v

/-- `g(Λ̇(u,v),w) = -(∇_u(nk)(v,w) + ∇_v(nk)(u,w) - ∇_w(nk)(u,v))`. -/
theorem symbolsDot_pair (u v w : X) : P.h (r.val,x) (symbolsDot P r.val x u v) w =
    -(cov (riemannian P r).toSmoothMetric (nk P r) x ![u,v,w] +
      cov (riemannian P r).toSmoothMetric (nk P r) x ![v,u,w] -
        cov (riemannian P r).toSmoothMetric (nk P r) x ![w,u,v]) := by
  have h₁ := ((metric_time P r x).clm_apply (symbols_deriv P r x u v)).clm_apply
    (hasDerivWithinAt_const r.val _ w)
  have h₂ := (((metric_space_time P r x u v w).add (metric_space_time P r x v u w)).sub
    (metric_space_time P r x w u v)).const_mul (1/2:ℝ)
  have h := (time_unique J _ r.property).eq_deriv _ h₁ (h₂.congr
    (fun s hs => symbols_pair P ⟨s,hs⟩ x u v w) (symbols_pair P r x u v w))
  simp only [map_zero,add_zero,_root_.add_apply] at h
  have hs := symbols_symm P r x
  have hk := second_symm P r x
  rw [nk_cov,nk_cov,nk_cov,hs v u,hs w u,hs w v,hk v (symbols P r.val x u w),
    hk u (symbols P r.val x v w)]
  change -(2 * P.n (r.val,x)) * second P r x (symbols P r.val x u v) w +
    P.h (r.val,x) (symbolsDot P r.val x u v) w = _ at h
  linarith

/-- The external derivative on the leaves in the fixed labels. -/
theorem covariant_apply {G : ℝ → Field X V i} (hG : SmoothFields J.carrier G) (u : X)
    (w : Fin i → X) : covariant P G r.val x (Fin.cons u w) =
      fderiv ℝ (fun y => G r.val y w) x u -
        ∑ j, G r.val x (update w j (symbols P r.val x u (w j))) := by
  rw [covariant_eq]
  exact cov_cartesian (riemannian P r) (hG.slice r.property) x u w

/-- The external derivative of a smooth family is a smooth family. -/
theorem covariant_smooth {G : ℝ → Field X V i} (hG : SmoothFields J.carrier G) :
    SmoothFields J.carrier (covariant P G) := by
  intro K z hz
  have hc (w : Fin i → X) (u : X) (j k : Fin i) : Slab.Smooth J.carrier fun z : Event =>
      update w j (symbols P z.1 z.2 u (w j)) k := by
    rcases eq_or_ne k j with rfl | hk
    · simpa only [update_self] using symbols_smooth P u (w k)
    · simp only [update_of_ne hk]
      exact fun _ _ => ⟨univ,fun _ => w k,isOpen_univ,mem_univ _,contDiffOn_const,EventuallyEq.rfl⟩
  let w : Fin i → X := tupleAxis fun k => K k.succ
  let u : X := Sobolev.axis (K 0)
  have hw : (tupleAxis K : Fin (i+1) → X) = Fin.cons u w :=
    funext fun k => by refine Fin.cases rfl (fun k => rfl) k
  have h := slab_comp (slab_pair (slab_spatial (hG.eval w) u)
    (slab_pi fun j => hG.eval_moving (hc w u j)))
      (a := fun v : V × (Fin i → V) => v.1 - ∑ j, v.2 j)
      (contDiff_fst.sub (ContDiff.sum fun j _ => (contDiff_apply ℝ V j).comp contDiff_snd))
  refine (h z hz).congr ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [hw]
  exact (covariant_apply P ⟨y.1,hy.1⟩ y.2 hG u w).symm

/-- `∂_t(∇G)(u,w) = (∇Ġ)(u,w) - ∑_j G(…,Λ̇(u,w_j),…)`. -/
theorem covariant_dot {G : ℝ → Field X V i} (hG : SmoothFields J.carrier G) (u : X)
    (w : Fin i → X) : dot J.carrier (covariant P G) r.val x (Fin.cons u w) =
      cov (riemannian P r).toSmoothMetric (dot J.carrier G r.val) x (Fin.cons u w) -
        ∑ j, G r.val x (update w j (symbolsDot P r.val x u (w j))) := by
  have hu := time_unique J _ r.property
  have h₁ := (covariant_smooth P hG).deriv r.property x (Fin.cons u w)
  have h₂ := hG.space_deriv r.property hu x u w
  have h₃ (j : Fin i) : HasDerivWithinAt (fun s => G s x (update w j (symbols P s x u (w j))))
      (dot J.carrier G r.val x (update w j (symbols P r.val x u (w j))) +
        G r.val x (update w j (symbolsDot P r.val x u (w j)))) J.carrier r.val := by
    have hm (k : Fin i) : HasDerivWithinAt (fun s => update w j (symbols P s x u (w j)) k)
        (update (0 : Fin i → X) j (symbolsDot P r.val x u (w j)) k) J.carrier r.val := by
      rcases eq_or_ne k j with rfl | hk
      · simpa only [update_self] using symbols_deriv P r x u (w k)
      · simp only [update_of_ne hk]
        exact hasDerivWithinAt_const r.val _ (w k)
    refine (hG.moving r.property hm).congr_deriv (congrArg (_ + ·) ?_)
    rw [Finset.sum_eq_single j]
    · exact congrArg (G r.val x) (by simp only [update_self]; exact update_idem _ _ _)
    · intro k _ hk
      rw [update_of_ne hk]
      exact (G r.val x).map_update_zero _ k
    · exact fun h => absurd (Finset.mem_univ j) h
  have h₄ := h₂.sub (HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => h₃ j)
  have h := hu.eq_deriv _ h₁ (h₄.congr (fun s hs => covariant_apply P ⟨s,hs⟩ x hG u w)
    (covariant_apply P r x hG u w))
  refine h.trans (Eq.trans ?_ (congrArg (· - _)
    (cov_cartesian (riemannian P r) (hG.dot_smooth.slice r.property) x u w).symm))
  rw [Finset.sum_add_distrib]
  exact (sub_sub _ _ _).symm

/-- At every point `|∂_t(∇G)| ≤ |∇Ġ| + 3|∇(nk)||G|`. -/
theorem covariant_dot_length {G : ℝ → Field X V 1} (hG : SmoothFields J.carrier G) :
    let hg := riemannian P r
    length hg (dot J.carrier (covariant P G) r.val) x ≤
      length hg (cov hg.toSmoothMetric (dot J.carrier G r.val)) x +
        3 * length hg (cov hg.toSmoothMetric (nk P r)) x * length hg (G r.val) x := by
  intro hg
  obtain ⟨b,hb⟩ := exists_ortho hg x
  let N : Ix₃ → ℝ := fun q => cov hg.toSmoothMetric (nk P r) x ![b q.1,b q.2.1,b q.2.2]
  let S : (Fin 3 × Fin 3) × Fin 3 → ℝ := fun q =>
    metric P r x (symbolsDot P r.val x (b q.1.1) (b q.1.2)) (b q.2)
  let v : Fin 3 → V := fun k => G r.val x ![b k]
  have hN : length hg (cov hg.toSmoothMetric (nk P r)) x = arrayNorm N := array_three hg hb _
  have hS : arrayNorm S ≤ 3 * arrayNorm N := by
    let e₁ : (Fin 3 × Fin 3) × Fin 3 ≃ Ix₃ := ⟨fun q => (q.1.1,q.1.2,q.2),
      fun q => ((q.1,q.2.1),q.2.2),fun _ => rfl,fun _ => rfl⟩
    let e₂ : (Fin 3 × Fin 3) × Fin 3 ≃ Ix₃ := ⟨fun q => (q.1.2,q.1.1,q.2),
      fun q => ((q.2.1,q.1),q.2.2),fun _ => rfl,fun _ => rfl⟩
    let e₃ : (Fin 3 × Fin 3) × Fin 3 ≃ Ix₃ := ⟨fun q => (q.2,q.1.1,q.1.2),
      fun q => ((q.2.1,q.2.2),q.1),fun _ => rfl,fun _ => rfl⟩
    have he : S = fun q => -((N ∘ e₁) q + (N ∘ e₂) q - (N ∘ e₃) q) := funext fun q =>
      symbolsDot_pair P r x (b q.1.1) (b q.1.2) (b q.2)
    have h₁ := Lapse.arrayNorm_two (fun q => (N ∘ e₁) q + (N ∘ e₂) q) (N ∘ e₃)
    have h₂ := arrayNorm_add (N ∘ e₁) (N ∘ e₂)
    rw [arrayNorm_reindex,arrayNorm_reindex] at h₂
    rw [arrayNorm_reindex] at h₁
    rw [he,Lapse.arrayNorm_neg]
    refine h₁.trans ?_
    have h₃ : arrayNorm (fun q => (N ∘ e₁) q + (N ∘ e₂) q) ≤ arrayNorm N + arrayNorm N := h₂
    linarith
  have h₀ (q : Fin 3 × Fin 3) : dot J.carrier (covariant P G) r.val x ![b q.1,b q.2] =
      cov hg.toSmoothMetric (dot J.carrier G r.val) x ![b q.1,b q.2] +
        -∑ k, S (q,k) • v k := by
    refine (covariant_dot P r x hG (b q.1) ![b q.2]).trans ((sub_eq_add_neg _ _).trans ?_)
    refine congrArg (fun z : V => cov hg.toSmoothMetric (dot J.carrier G r.val) x
      ![b q.1,b q.2] + -z) ?_
    rw [Fin.sum_univ_one]
    refine Eq.trans (congrArg (G r.val x) ?_)
      (one_expand (g := metric P r) hb (G r.val) (symbolsDot P r.val x (b q.1) (b q.2)))
    exact funext fun k => by rw [Fin.fin_one_eq_zero k]; rfl
  rw [norms_two hg hb,norms_two hg hb,norms_one hg hb (G r.val),hN]
  simp only [h₀]
  refine (arrayNorm_vectors _ _).trans (add_le_add_right ?_ _)
  simp only [norm_neg]
  exact (arrayNorm_combination S v).trans
    (mul_le_mul_of_nonneg_right hS (arrayNorm_nonneg _))

end Leaf

namespace BufferData

variable {s b c l C_S H t : ℝ} (B : BufferData s b c l C_S H)

/-- The leaf norm at time t, for the current metric and its measure. -/
def leafNorm (ht : t ∈ Icc s b) (p : ℝ≥0∞) (U : Field X V i) : ℝ≥0∞ :=
  eLpNorm (length (Leaf.riemannian B.space (B.time ht)) U) p
    (volumeMeasure (Leaf.riemannian B.space (B.time ht)))

/-- **Lemma** `st:fd042-1:connection-variation`. For `s < b` and a smooth external one-form G on the
leaves `‖∂_t(∇G)‖₂ ≤ ‖∇Ġ‖₂ + 3H‖G‖₆`. The norms may be infinite. -/
theorem connection_variation (hs : s < b) {G : ℝ → Field X V 1}
    (hG : SmoothFields (Icc s b) G) (ht : t ∈ Icc s b) :
    B.leafNorm ht 2 (dot (Icc s b) (Leaf.covariant B.space G) t) ≤
      B.leafNorm ht 2 (cov (Leaf.riemannian B.space (B.time ht)).toSmoothMetric
        (dot (Icc s b) G t)) + ENNReal.ofReal (3 * H) * B.leafNorm ht 6 (G t) := by
  rw [← B.full hs] at hG ⊢
  let r := B.time ht
  let hg := Leaf.riemannian B.space r
  let μ := volumeMeasure hg
  let N := length hg (cov hg.toSmoothMetric (Leaf.nk B.space r))
  let F := length hg (G t)
  let D := length hg (cov hg.toSmoothMetric (dot B.J.carrier G t))
  have hN : AEStronglyMeasurable N μ :=
    (((Leaf.nk_smooth B.space r).derivative hg.toSmoothMetric).length_continuous hg
      ).aestronglyMeasurable
  have hF : AEStronglyMeasurable F μ :=
    ((hG.slice r.property).length_continuous hg).aestronglyMeasurable
  have hD : AEStronglyMeasurable D μ :=
    (((hG.dot_smooth.slice r.property).derivative hg.toSmoothMetric).length_continuous hg
      ).aestronglyMeasurable
  have hK : eLpNorm N 3 μ ≤ ENNReal.ofReal H :=
    (Leaf.le_bounds B.space r).2.2.2.2.trans (B.bound t ht)
  letI : ENNReal.HolderTriple 3 6 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num⟩
  have h₁ : eLpNorm (fun x => 3 * N x * F x) 2 μ ≤
      ENNReal.ofReal 3 * eLpNorm N 3 μ * eLpNorm F 6 μ :=
    eLpNorm_le_mul_of_ae_le_mul hN hF (by norm_num) (.of_forall fun x => by
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)])
  have h₂ : eLpNorm (length hg (dot B.J.carrier (Leaf.covariant B.space G) t)) 2 μ ≤
      eLpNorm (fun x => D x + 3 * N x * F x) 2 μ :=
    eLpNorm_mono_real fun x => by
      rw [Real.norm_of_nonneg (length_nonneg hg _ x)]
      exact Leaf.covariant_dot_length B.space r x hG
  refine h₂.trans ((eLpNorm_add_le hD ((hN.const_mul 3).mul hF) (by norm_num)).trans ?_)
  refine add_le_add_right (h₁.trans ?_) _
  rw [ENNReal.ofReal_mul (by norm_num)]
  gcongr
  exact le_rfl

end BufferData
end Curvature.Coulomb
