import Curvature.Initial.AngularDecay.Chart
import Curvature.Parabolic.Pointwise.Basic

/-!
# Restriction of mixed decay estimates to the angular curve

In a chart, each derivative along the curve is a finite sum of
parameter and graph derivatives with smooth coefficients depending
only on the curve parameter. Only the bounds at its base point
are needed.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Curve
open Parabolic.Pointwise (Point)
open Sobolev (directional)
abbrev Domain := Point Plane

variable {J : Set ℝ} {Λ : Set Plane} {τ : ℝ → Plane}
    {r : Domain → ℝ} {a : ℝ → ℝ} {f f' : Space → ℝ}

def change (τ : ℝ → Plane) (p : Space) : Domain := (τ p.1,p.2)

structure Data (J : Set ℝ) (Λ : Set Plane) (τ : ℝ → Plane) : Prop where
  open_J : IsOpen J
  open_Λ : IsOpen Λ
  zero : 0 ∈ J
  smooth : ContDiffOn ℝ ∞ τ J
  maps : MapsTo τ J Λ

structure Weight (Λ : Set Plane) (b : Plane) (r : Domain → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ r (Λ ×ˢ interior)
  bound : ∀ l : List Domain, ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ interior,
    ‖directional l r (b,z)‖ ≤ C * power (-(m:ℝ)) z.2

inductive Expression (J : Set ℝ) (Λ : Set Plane) (τ : ℝ → Plane) : (Space → ℝ) → Prop
  | term {a : ℝ → ℝ} {r : Domain → ℝ} (ha : ContDiffOn ℝ ∞ a J) (hr : Weight Λ (τ 0) r) :
      Expression J Λ τ (fun p => a p.1 * r (change τ p))
  | add {f g : Space → ℝ} (hf : Expression J Λ τ f) (hg : Expression J Λ τ g) :
      Expression J Λ τ (fun p => f p + g p)
  | congr {f g : Space → ℝ} (hf : Expression J Λ τ f) (he : EqOn g f (J ×ˢ interior)) :
      Expression J Λ τ g

variable (h : Data J Λ τ)
include h

theorem smooth_change : ContDiffOn ℝ ∞ (change τ) (J ×ˢ interior) :=
  (h.smooth.comp contDiffOn_fst (fun _ hx => hx.1)).prodMk contDiffOn_snd

theorem Expression.smooth (hf : Expression J Λ τ f) :
    ContDiffOn ℝ ∞ f (J ×ˢ interior) := by
  induction hf with
  | term ha hr =>
    exact (ha.comp contDiffOn_fst (fun _ hx => hx.1)).mul
      (hr.smooth.comp (smooth_change h) fun _ hx => ⟨h.maps hx.1,hx.2⟩)
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | congr _ he hi => exact hi.congr he

omit h in
theorem Expression.sum {ι : Type*} (s : Finset ι) {U : ι → Space → ℝ}
    (hu : ∀ i, Expression J Λ τ (U i)) :
    Expression J Λ τ (fun p => ∑ i ∈ s, U i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : Weight Λ (τ 0) (fun _ => 0) := by
      refine ⟨contDiffOn_const,fun l m => ⟨0,le_rfl,fun _ _ => ?_⟩⟩
      have he : directional l (fun _ => (0:ℝ)) = fun _ => 0 := by
        induction l with
        | nil => rfl
        | cons i l ih => simp [directional,ih]
      simp [he]
    exact (Expression.term (τ := τ) (contDiffOn_const (c := (0:ℝ))) hz).congr fun _ _ => by simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hu i).add ih

theorem Expression.weight (hf : Expression J Λ τ f) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ interior, ‖f (atZero z)‖ ≤ C * power (-(m:ℝ)) z.2 := by
  induction hf with
  | @term a r ha hr =>
    obtain ⟨C,hC,hb⟩ := hr.bound [] m
    refine ⟨‖a 0‖ * C,by positivity,fun z hz => ?_⟩
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb _ hz) (norm_nonneg _)
  | add _ _ ih ih' =>
    obtain ⟨C,hC,hb⟩ := ih
    obtain ⟨D,hD,ha⟩ := ih'
    exact ⟨C+D,by positivity,fun z hz => (norm_add_le ..).trans
      ((add_le_add (hb z hz) (ha z hz)).trans_eq (add_mul ..).symm)⟩
  | congr _ he ih =>
    obtain ⟨C,hC,hb⟩ := ih
    exact ⟨C,hC,fun z hz => (congrArg norm (he (show atZero z ∈ J ×ˢ interior from
      ⟨h.zero,hz⟩))).trans_le (hb z hz)⟩

theorem nextWeight (hr : Weight Λ (τ 0) r) (v : Domain) :
    Weight Λ (τ 0) (fun p => fderiv ℝ r p v) := by
  refine ⟨(hr.smooth.fderiv_of_isOpen (h.open_Λ.prod interior_open)
    (m := ∞) (by simp)).clm_apply contDiffOn_const,fun l m => ?_⟩
  have he : directional (l ++ [v]) r = directional l (fun p => fderiv ℝ r p v) := by
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.cons_append,directional,ih]
  exact he ▸ hr.bound (l ++ [v]) m

def tangent (τ : ℝ → Plane) (v : Space) (t : ℝ) : Domain := (fderiv ℝ τ t v.1,v.2)

theorem term_diff (v : Space) (ha : ContDiffOn ℝ ∞ a J) (hr : Weight Λ (τ 0) r) :
    Expression J Λ τ (diff v (fun p => a p.1 * r (change τ p))) := by
  let e := Module.finBasis ℝ Domain
  let b := fun t => fderiv ℝ a t v.1
  let c := fun i t => a t * e.repr (tangent τ v t) i
  have hb : ContDiffOn ℝ ∞ b J :=
    (ha.fderiv_of_isOpen h.open_J (m := ∞) (by simp)).clm_apply contDiffOn_const
  have ht : ContDiffOn ℝ ∞ (tangent τ v) J :=
    ((h.smooth.fderiv_of_isOpen h.open_J (m := ∞) (by simp)).clm_apply
      contDiffOn_const).prodMk contDiffOn_const
  have hc (i) : ContDiffOn ℝ ∞ (c i) J :=
    ha.mul ((e.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn ht)
  have he := Expression.sum (J := J) (Λ := Λ) (τ := τ) Finset.univ fun i =>
    Expression.term (hc i) (nextWeight h hr (e i))
  refine ((Expression.term hb hr).add he).congr ?_
  intro p hp
  have hm := h.open_J.mem_nhds hp.1
  have ha' := (ha.contDiffAt hm).differentiableAt (by simp)
  have hτ := (h.smooth.contDiffAt hm).differentiableAt (by simp)
  have hd := (hr.smooth.contDiffAt ((h.open_Λ.prod interior_open).mem_nhds
    (show change τ p ∈ Λ ×ˢ interior from ⟨h.maps hp.1,hp.2⟩))).differentiableAt (by simp)
  have h₁ := ha'.hasFDerivAt.comp p hasFDerivAt_fst
  have h₂ := hd.hasFDerivAt.comp (f := change τ) p
    ((hτ.hasFDerivAt.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  have hv := DFunLike.congr_fun (h₁.mul h₂).fderiv v
  refine hv.trans ?_
  have he' := congrArg (fderiv ℝ r (change τ p)) (e.sum_repr (tangent τ v p.1))
  simp only [map_sum,map_smul,smul_eq_mul] at he'
  change a p.1 * (fderiv ℝ r (change τ p) (tangent τ v p.1)) +
    r (change τ p) * b p.1 =
      b p.1 * r (change τ p) + ∑ i, c i p.1 * fderiv ℝ r (change τ p) (e i)
  rw [← he',Finset.mul_sum,add_comm,mul_comm (r _)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm)

theorem Expression.diff (hf : Expression J Λ τ f) (v : Space) :
    Expression J Λ τ (AngularDecay.diff v f) := by
  induction hf with
  | term ha hr => exact term_diff h v ha hr
  | add hf hg ih ih' =>
    refine (ih.add ih').congr fun p hp => ?_
    have hm := (h.open_J.prod interior_open).mem_nhds hp
    have hh := ((hf.smooth h).contDiffAt hm).differentiableAt (by simp)
    have hh' := ((hg.smooth h).contDiffAt hm).differentiableAt (by simp)
    exact DFunLike.congr_fun (hh.hasFDerivAt.add hh'.hasFDerivAt).fderiv v
  | congr _ he ih =>
    exact ih.congr fun p hp => DFunLike.congr_fun
      ((he.eventuallyEq_of_mem ((h.open_J.prod interior_open).mem_nhds hp)).fderiv_eq (𝕜 := ℝ)) v

theorem Expression.ordered (hf : Expression J Λ τ f) (l : List Space) :
    Expression J Λ τ (directional l f) := by
  induction l with
  | nil => exact hf
  | cons v l ih => exact ih.diff h v

end Curve
end Curvature.Initial.AngularDecay
