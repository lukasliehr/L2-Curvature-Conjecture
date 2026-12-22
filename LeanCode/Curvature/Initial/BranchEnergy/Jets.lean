import Curvature.Initial.BranchEnergy.Classical

/-!
# Time derivatives of classical representatives

The bounded evaluations on H³ and H² identify the time derivatives
of p and ∂p even at an endpoint. This lets us compute the jet of
the flux from its value path, with no regularity requirement on an
operator family acting at negative order.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open PlanarHeat (I)
open Sobolev (Hs)
open Parabolic.Graph (Plane)
open ForcedStrip.Norms (Horizontal Represents)
open Horizontal.FourierDerivative (derivative part)
open PlanarMultipliers (Field)
open BranchProducts (derivative_rep part_smooth)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000

variable {b : ℝ}

def eval (hb : ((2:ℕ):ℝ)/2 < b) (y : Plane) : Horizontal b →L[ℂ] ℂ := by
  have hn : 0 ≤ b := by linarith
  let L : Horizontal b →ₗ[ℂ] ℂ := {
    toFun := fun u => u.representative y
    map_add' := by
      intro u v
      refine (congrFun (Hs.representative_unique hb (u+v) (hs₀ := hn)
        ((Hs.representative_continuous hb u).add (Hs.representative_continuous hb v)) ?_) y).symm
      rw [map_add]
      exact ((Hs.representative_ae hb u hn).add (Hs.representative_ae hb v hn)).trans
        (Lp.coeFn_add _ _).symm
    map_smul' := by
      intro c u
      refine (congrFun (Hs.representative_unique hb (c • u) (hs₀ := hn)
        ((Hs.representative_continuous hb u).const_smul c) ?_) y).symm
      rw [map_smul]
      exact ((Hs.representative_ae hb u hn).const_smul c).trans (Lp.coeFn_smul _ _).symm }
  exact L.mkContinuous (Sobolev.embeddingConstant 2 b).toReal fun x =>
    Hs.representative_bound hb x y

theorem eval_eq (hb : ((2:ℕ):ℝ)/2 < b) (y : Plane)
    {f : Field} {u : Horizontal b} (hu : Represents f u) (hf : Continuous f) :
    eval hb y u = f y :=
  (congrFun (Hs.representative_unique hb u hf
    (PlanarMultipliers.physical (by linarith) hu).symm) y).symm

variable {r : ℝ} {P : Path r} {p q : ℝ → Field}

structure Jet (P : Path r) (p : ℝ → Field) : Prop where
  rep : ∀ t ∈ I r, Represents (p t) (P.val t)
  smooth : ∀ t ∈ I r, ContDiff ℝ ∞ (p t)

def Rate (p q : ℝ → Field) (r : ℝ) : Prop :=
  ∀ t ∈ I r, ∀ y, HasDerivWithinAt (fun s => p s y) (q t y) (I r) t

theorem Jet.rate (hp : Jet P p) (hr : -2 < r) (hd : Rate p q r) {t : ℝ} (ht : t ∈ I r) :
    Represents (q t) (P.dt t) := by
  have he (y : Plane) : q t y = (P.dt t).representative y := by
    let L := (eval (b := 3) (by norm_num) y).restrictScalars ℝ
    have hh := L.hasFDerivAt.comp_hasDerivWithinAt t (P.has t ht)
    have h₁ : HasDerivWithinAt (fun s => p s y) (L (P.dt t)) (I r) t :=
      hh.congr_of_mem (fun s hs => (eval_eq (by norm_num) y (hp.rep s hs) (hp.smooth s hs).continuous).symm) ht
    exact (uniqueDiffOn_Icc hr t ht).eq_deriv _ (hd t ht y) h₁
  rw [funext he]
  exact PlanarMultipliers.represents (by norm_num)
    (Hs.representative_ae (by norm_num) _ _).symm

theorem Jet.gradient (hp : Jet P p) (hr : -2 < r) (hd : Rate p q r)
    (sq : ∀ t ∈ I r, ContDiff ℝ ∞ (q t)) (i : Fin 2) :
    Rate (fun s => part i (p s)) (fun s => part i (q s)) r := by
  intro t ht y
  let ev := eval (b := 3-1) (by norm_num) y
  let L := (ev.comp (derivative 3 i)).restrictScalars ℝ
  have hh := L.hasFDerivAt.comp_hasDerivWithinAt t (P.has t ht)
  have he : L (P.dt t) = part i (q t) y :=
    eval_eq (by norm_num) y (derivative_rep i (hp.rate hr hd ht) (sq t ht)) (part_smooth i (sq t ht)).continuous
  dsimp only
  rw [← he]
  exact hh.congr_of_mem (fun s hs => (eval_eq (by norm_num) y (derivative_rep i (hp.rep s hs)
    (hp.smooth s hs)) (part_smooth i (hp.smooth s hs)).continuous).symm) ht

abbrev RowField := Fin 2 → ℝ → Field

def product (K : RowField) (p : ℝ → Field) (t : ℝ) (y : Plane) :=
  ∑ j, K j t y * part j (p t) y

def productRate (K dK : RowField) (p q : ℝ → Field) (t : ℝ) (y : Plane) :=
  ∑ j, (K j t y * part j (q t) y + dK j t y * part j (p t) y)

theorem Jet.product_rate (hp : Jet P p) (hr : -2 < r) (hd : Rate p q r)
    (sq : ∀ t ∈ I r, ContDiff ℝ ∞ (q t)) {K dK : RowField}
    (hk : ∀ j, Rate (K j) (dK j) r) :
    Rate (product K p) (productRate K dK p q) r := by
  intro t ht y
  refine HasDerivWithinAt.fun_sum fun j _ => ?_
  exact ((hk j t ht y).mul (hp.gradient hr hd sq j t ht y)).congr_deriv (add_comm _ _)

end Curvature.Initial.BranchEnergy
