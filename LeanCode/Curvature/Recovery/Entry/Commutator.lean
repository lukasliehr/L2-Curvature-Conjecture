import Curvature.Connection.Equations.BoxLaplacianLapse
import Curvature.Recovery.Entry.Traces

/-!
# The commutator of the wave operator and the leaf Laplacian on the slab

For `st:fd171-2:laplacian`. The identities of the connection setting are written with the frame
derivatives of the slab, at the two caps too. With `F = □u` and `H = Δu + a·du` one has
`T²u = H - F`. So `R_u = [□,Δ]u - 4a·dF - 2VF` contains no derivative of `F`, and
`-4a·dH - 2VH` is a divergence plus a fixed quadratic form in the connection times `H`.
-/

open Module Set
open scoped ContDiff
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse.Framed

open Bel (ChartPoint)
open Connection (Family BoxIndex boxFamily)
open Connection.Family
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {s : ℝ} (B : Framed s) {hm : B.Maximal} {z : ChartPoint} {u f : ChartPoint → ℝ}

/-- `V = |k|² + |a|²`. -/
def potential (z : ChartPoint) : ℝ := ∑ i, ∑ j, B.kk i j z ^ 2 + ∑ i, B.a i z ^ 2

/-- The words `d_i d_j u` and `d_i T u`. -/
def secondWord (u : ChartPoint → ℝ) (z : ChartPoint) : (Fin 3 × Fin 3) ⊕ Fin 3 → ℝ
  | .inl p => B.ds (B.ds u p.2) p.1 z
  | .inr i => B.ds (B.dT u) i z

/-- The words `d_i u` and `T u`. -/
def firstWord (u : ChartPoint → ℝ) (z : ChartPoint) : Fin 3 ⊕ Unit → ℝ
  | .inl i => B.ds u i z
  | .inr _ => B.dT u z

/-- The products of the remainder of the commutator. -/
def boxTerm (u : ChartPoint → ℝ) : BoxIndex → ChartPoint → ℝ
  | .inl h, z => B.value (conn * conn) h.1 z * B.secondWord u z h.2
  | .inr h, z => B.value boxFamily h.1 z * B.firstWord u z h.2

/-- `R_u = [□,Δ]u - 4a·dF - 2VF` with `F = □u`. -/
def laplacianRest (u : ChartPoint → ℝ) (z : ChartPoint) : ℝ :=
  B.box (B.lap u) z - B.lap (B.box u) z - 4 * ∑ i, B.a i z * B.ds (B.box u) i z -
    2 * B.potential z * B.box u z

/-! ### Signs -/

theorem dT_neg (hf : ContDiffOn ℝ ∞ f (slab s)) (hz : z ∈ slab s) :
    B.dT (fun y => -f y) z = -B.dT f z :=
  DFunLike.congr_fun ((((hf.differentiableOn (by simp) z hz).hasFDerivWithinAt).neg
    ).fderivWithin (B.unique z hz)) _

theorem dT_congr (hz : z ∈ slab s) (he : EqOn u f (slab s)) : B.dT u z = B.dT f z := by
  rw [dT,dT,fderivWithin_congr he (he hz)]

theorem box_neg (hf : ContDiffOn ℝ ∞ f (slab s)) (hz : z ∈ slab s) :
    B.box (fun y => -f y) z = -B.box f z := by
  have h₁ : B.dT (B.dT fun y => -f y) z = -B.dT (B.dT f) z :=
    (B.dT_congr hz fun y hy => B.dT_neg hf hy).trans (B.dT_neg (B.dT_smooth hf) hz)
  have h₂ (i : Fin 3) : B.ds (fun y => -f y) i z = -B.ds f i z := B.ds_neg hf hz i
  have h₃ (i : Fin 3) : B.ds (B.ds (fun y => -f y) i) i z = -B.ds (B.ds f i) i z :=
    (B.ds_congr hz (fun y hy => B.ds_neg hf hy i) i).trans (B.ds_neg (B.ds_smooth hf i) hz i)
  rw [box,box,spatialWave,spatialWave,lap,lap,h₁]
  simp only [h₂,h₃,mul_neg,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  ring

/-! ### Transfer from the setting -/

theorem setting_point (hz : z ∈ slab s) : ∃ q : B.times × Angular.Space, incl q = z :=
  ⟨B.over z,B.incl_over hz⟩

theorem setting_potential (q : B.times × Angular.Space) :
    (setting hm).normSqK q + (setting hm).normSqA q = B.potential (incl q) := by
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · rw [setting_k]
  · rw [setting_a]

theorem setting_words (hu : ContDiffOn ℝ ∞ u (slab s)) (q : B.times × Angular.Space) :
    (∀ w, (setting hm).secondWord (u ∘ incl) q w = B.secondWord u (incl q) w) ∧
      ∀ w, (setting hm).firstWord (u ∘ incl) q w = B.firstWord u (incl q) w := by
  constructor
  · rintro (⟨i,j⟩ | i)
    · change (setting hm).d (fun y => (setting hm).d (u ∘ incl) y j) q i = _
      rw [show (fun y => (setting hm).d (u ∘ incl) y j) = B.ds u j ∘ incl from
        funext fun y => setting_ds y hu j]
      exact setting_ds q (B.ds_smooth hu j) i
    · change (setting hm).d ((setting hm).T (u ∘ incl)) q i = _
      rw [setting_dT_fun hu]
      exact setting_ds q (B.dT_smooth hu) i
  · rintro (i | _)
    · exact setting_ds q hu i
    · exact setting_dT q hu

theorem setting_boxTerm (hu : ContDiffOn ℝ ∞ u (slab s)) (q : B.times × Angular.Space)
    (h : BoxIndex) : (setting hm).boxTerm (u ∘ incl) q h = B.boxTerm u h (incl q) := by
  rcases h with ⟨h,w⟩ | ⟨h,w⟩
  · exact congrArg₂ (· * ·) (congrFun (setting_value hm (conn * conn) h) q)
      ((B.setting_words hu q).1 w)
  · exact congrArg₂ (· * ·) (congrFun (setting_value hm boxFamily h) q)
      ((B.setting_words hu q).2 w)

/-- Fixed combinations of equal functions, over an arbitrary finite index type. -/
theorem combination_congr {α : Type*} [Fintype α] (c : α → ℝ) {x y : α → ℝ} (h : ∀ a, x a = y a) :
    ∑ a, c a * x a = ∑ a, c a * y a := Finset.sum_congr rfl fun a _ => by rw [h a]

/-- The Coulomb commutator on the slab. The coefficients are chosen before the product. -/
theorem box_commutator_list : ∃ c : BoxIndex → ℝ, ∀ {s : ℝ} (B : Framed s), B.Maximal → B.Vacuum →
    B.Coulomb → ∀ {u : ChartPoint → ℝ}, ContDiffOn ℝ ∞ u (slab s) → ∀ z ∈ slab s,
      B.box (B.lap u) z - B.lap (B.box u) z =
        -(4 * ∑ i, ∑ j, B.kk i j z * B.ds (B.ds (B.dT u) j) i z) -
          2 * ∑ i : Fin 3, ∑ j : Fin 3, B.R (i.succ,0,j.succ,0) z * B.ds (B.ds u j) i z -
          4 * ∑ i, B.a i z * B.ds (B.dT (B.dT u)) i z -
          2 * B.potential z * B.dT (B.dT u) z -
          2 * ∑ i, B.dT (B.a i) z * B.ds (B.dT u) i z + ∑ h, c h * B.boxTerm u h z := by
  obtain ⟨c,hc⟩ := Connection.wave_laplacian_commutator.{0,0,0}
  refine ⟨c,fun {s} B hm hv hC {u} hu z hz => ?_⟩
  obtain ⟨q,rfl⟩ := B.setting_point hz
  have hT := B.dT_smooth hu
  have h := hc (setting hm) (setting_vacuum (hm := hm) hv) (setting_coulomb.mpr hC) (u ∘ incl)
    (setting_smooth hu) q
  have hd {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab s)) (j : Fin 3) :
      (fun y => (setting hm).d (f ∘ incl) y j) = B.ds f j ∘ incl :=
    funext fun y => setting_ds y hf j
  have ha (i : Fin 3) : (setting hm).a i = B.a i ∘ incl := funext fun y => setting_a y i
  have hl : (setting hm).lap (u ∘ incl) = B.lap u ∘ incl := funext (setting_lap hu)
  have hb : (setting hm).box (u ∘ incl) = B.box u ∘ incl := funext (setting_box hu)
  rw [Connection.operatorComm,hl,hb,setting_box (B.lap_smooth hu),setting_lap (B.box_smooth hu),
    combination_congr c (B.setting_boxTerm hu q),setting_dT_fun hu,setting_dT_fun hT,
    B.setting_potential] at h
  refine h.trans ?_
  congr 1
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · refine congrArg (fun x => -(4 * x)) (Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => ?_)
          rw [setting_k,hd hT]
          exact congrArg _ (setting_ds q (B.ds_smooth hT j) i)
        · refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => ?_)
          rw [setting_electric,hd hu]
          exact congrArg _ (setting_ds q (B.ds_smooth hu j) i)
      · refine congrArg (4 * ·) (Finset.sum_congr rfl fun i _ => ?_)
        exact congrArg₂ (· * ·) (setting_a q i) (setting_ds q (B.dT_smooth hT) i)
  · refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [ha]
    exact congrArg₂ (· * ·) (setting_dT q (B.a_smooth i)) (setting_ds q hT i)

/-- `Δ(n²F) = n²(ΔF + 4a·dF + 2VF)` on the slab. -/
theorem lap_square (hm : B.Maximal) (hv : B.Vacuum) (hf : ContDiffOn ℝ ∞ f (slab s))
    (hz : z ∈ slab s) : B.lap (fun y => B.n y ^ 2 * f y) z = B.n z ^ 2 *
      (B.lap f z + 4 * ∑ i, B.a i z * B.ds f i z + 2 * B.potential z * f z) := by
  obtain ⟨q,rfl⟩ := B.setting_point hz
  have h := (setting hm).lap_square_mul (setting_vacuum (hm := hm) hv) (setting_smooth hf) q
  have hn : (fun y => Curvature.lapse NormalizedPhase.Interval.model B.field
      (NormalizedPhase.Product.cutClock B.times) y ^ 2 * (f ∘ incl) y) =
        (fun y => B.n y ^ 2 * f y) ∘ incl := funext fun y => by
    rw [setting_lapse]
    rfl
  have hs : ∑ i, (setting hm).a i q * (setting hm).d (f ∘ incl) q i =
      ∑ i, B.a i (incl q) * B.ds f i (incl q) :=
    Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (setting_a q i) (setting_ds q hf i)
  rw [hn,setting_lap ((B.lapse_smooth.pow 2).mul hf),setting_lap hf,setting_lapse,
    B.setting_potential,hs] at h
  exact h

/-- The equation for `wF` with `w = n²` and `F = □u`, at every point of the closed slab. -/
theorem lapse_square_equation (hm : B.Maximal) (hv : B.Vacuum) (hu : ContDiffOn ℝ ∞ u (slab s))
    (hz : z ∈ slab s) : -B.lap (fun y => B.n y ^ 2 * B.box u y) z =
      B.n z ^ 2 * (B.box (fun y => -B.lap u y) z + B.laplacianRest u z) := by
  rw [B.lap_square hm hv (B.box_smooth hu) hz,B.box_neg (B.lap_smooth hu) hz,laplacianRest]
  ring

/-- The rest without `F`. The coefficients are chosen before the product. -/
theorem laplacianRest_list : ∃ (c : BoxIndex → ℝ) (r : (conn * conn).Index → ℝ),
    ∀ {s : ℝ} (B : Framed s), B.Maximal → B.Vacuum → B.Coulomb →
      ∀ {u : ChartPoint → ℝ}, ContDiffOn ℝ ∞ u (slab s) → ∀ z ∈ slab s, B.laplacianRest u z =
        -4 * ∑ i, ∑ j, B.kk i j z * B.ds (B.ds (B.dT u) j) i z +
          -2 * ∑ i : Fin 3, ∑ j : Fin 3, B.R (i.succ,0,j.succ,0) z * B.ds (B.ds u j) i z +
          -4 * ∑ i, B.ds (fun y => B.a i y * B.spatialWave u y) i z +
          (∑ h, r h * B.value (conn * conn) h z) * B.spatialWave u z +
          -2 * ∑ i, B.dT (B.a i) z * B.ds (B.dT u) i z + ∑ h, c h * B.boxTerm u h z := by
  obtain ⟨c,hc⟩ := box_commutator_list
  obtain ⟨r,hr⟩ := Connection.acceleration_potential_list.{0}
  refine ⟨c,r,fun {s} B hm hv hC {u} hu z hz => ?_⟩
  have hH := B.spatialWave_smooth hu
  have hF := B.box_smooth hu
  have hq : 4 * ∑ i, B.ds (B.a i) i z - 2 * B.potential z =
      ∑ h, r h * B.value (conn * conn) h z := by
    obtain ⟨q,rfl⟩ := B.setting_point hz
    have h := (setting hm).potential_eq (setting_vacuum (hm := hm) hv) hr q
    have ha (i : Fin 3) : (setting hm).a i = B.a i ∘ incl := funext fun y => setting_a y i
    rw [B.setting_potential,
      combination_congr r fun h => congrFun (setting_value hm (conn * conn) h) q,
      Finset.sum_congr rfl fun i _ => (congrArg (fun f => (setting hm).d f q i) (ha i)).trans
        (setting_ds q (B.a_smooth i) i)] at h
    exact h
  have h₂ (y : ChartPoint) : B.dT (B.dT u) y = B.spatialWave u y - B.box u y := by
    rw [box]
    ring
  have h₃ (i : Fin 3) : B.ds (B.dT (B.dT u)) i z =
      B.ds (B.spatialWave u) i z - B.ds (B.box u) i z :=
    (B.ds_congr hz (fun y _ => h₂ y) i).trans (B.ds_sub hH hF hz i)
  have h₄ (i : Fin 3) : B.ds (fun y => B.a i y * B.spatialWave u y) i z =
      B.ds (B.a i) i z * B.spatialWave u z + B.a i z * B.ds (B.spatialWave u) i z :=
    B.ds_mul (B.a_smooth i) hH hz i
  rw [laplacianRest,hc B hm hv hC hu z hz,← hq,h₂]
  simp only [h₃,h₄,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul]
  ring

end Curvature.Optical.Lapse.Framed
