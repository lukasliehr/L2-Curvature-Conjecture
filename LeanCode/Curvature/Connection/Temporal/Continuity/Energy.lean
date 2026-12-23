import Curvature.Connection.Temporal.Continuity.Estimates
import Curvature.Connection.Temporal.EnergyTest

/-!
# The energy step for slices and differences

For `st:connection:temporal-norms:continuity`, step 3. A second order operator
`L_t = G^{αβ}(t) ∂_α ∂_β + b^β(t) ∂_β` has divergence form with the density `ρ`, so the energy test
`st:fd040-2:exterior-paths` applies to a slice `Z(t)` with source `ρ L_t Z(t)` and to a difference
`Z(s) - Z(t)` with source `ρ L_t (Z(s) - Z(t))`. The second source is a path in `s` that vanishes at
`s = t`, because the increments of `G` and `b` are paths. Only this continuity uses increments, and
the uniform bound uses the slices alone.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Connection.Temporal.Continuity

open Harmonic (X)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Coulomb.Window (LpPath)
open Sobolev (axis classicalGradient)
open EnergyTest (Tested testBound exterior_paths)

local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- The operator `G^{αβ} ∂_α ∂_β + b^β ∂_β` on fields. -/
def Slab.op (S : Slab) (G : Fin 3 → Fin 3 → Event → ℝ) (b : Fin 3 → Event → ℝ) (Z : Event → ℝ)
    (z : Event) : ℝ :=
  ∑ α, ∑ β, G α β z * S.dx α (S.dx β Z) z + ∑ β, b β z * S.dx β Z z

/-- The operator with coefficients at the time t on functions of x. -/
def sliceOp (G : Fin 3 → Fin 3 → Event → ℝ) (b : Fin 3 → Event → ℝ) (t : ℝ) (v : X → ℝ) (x : X) :
    ℝ := ∑ α, ∑ β, G α β (t,x) * classicalGradient (classicalGradient v) x α β +
      ∑ β, b β (t,x) * classicalGradient v x β

/-- The matrix `ρ G` of the divergence form. -/
def fluxMatrix (ρ : Event → ℝ) (G : Fin 3 → Fin 3 → Event → ℝ) (z : Event) : Mat₃ :=
  Matrix.of fun α β => ρ z * G α β z

/-- Elliptic coefficients with a density for which the operator has divergence form. -/
structure Flux (S : Slab) (ℓ L κ : ℝ) (ρ : Event → ℝ) (G : Fin 3 → Fin 3 → Event → ℝ)
    (b : Fin 3 → Event → ℝ) : Prop where
  pos : 0 < ℓ
  smooth_ρ : ChartSmooth S.Ω ρ
  smooth_G : ∀ α β, ChartSmooth S.Ω (G α β)
  divergence : ∀ β, ∀ z ∈ S.Ω, ∑ α, S.dx α (fun y => ρ y * G α β y) z = ρ z * b β z
  density : ∀ t ∈ S.J, ∀ x : X, |ρ (t,x)| ≤ κ
  lower : ∀ t ∈ S.J, ∀ x v : X,
    ℓ * ‖v‖ ^ 2 ≤ ⟪euclideanOperator (fluxMatrix ρ G (t,x)) v,v⟫
  upper : ∀ t ∈ S.J, ∀ x : X, ‖euclideanOperator (fluxMatrix ρ G (t,x))‖ ≤ L

namespace Flux

variable {S : Slab} {ℓ L κ : ℝ} {ρ : Event → ℝ} {G : Fin 3 → Fin 3 → Event → ℝ}
  {b : Fin 3 → Event → ℝ} (C : Flux S ℓ L κ ρ G b)
include C

theorem entry_smooth (α β : Fin 3) : ChartSmooth S.Ω fun z => ρ z * G α β z :=
  C.smooth_ρ.mul (C.smooth_G α β)

variable {t : ℝ} (ht : t ∈ S.J) {v : X → ℝ} (hv : ContDiff ℝ ∞ v)
include ht hv

/-- The coordinate divergence of `ρ G Dv` is `ρ L_t v`. -/
theorem flux_divergence : ContDiff ℝ ∞ (fun x : X =>
      euclideanOperator (fluxMatrix ρ G (t,x)) (classicalGradient v x)) ∧
    LeafEquation.flatDiv (fun x : X =>
      euclideanOperator (fluxMatrix ρ G (t,x)) (classicalGradient v x)) =
        fun x => ρ (t,x) * sliceOp G b t v x := by
  have hq (α β : Fin 3) : ContDiff ℝ ∞ fun x : X => ρ (t,x) * G α β (t,x) :=
    Slab.slice_smooth ht (C.entry_smooth α β)
  have hg (β : Fin 3) : ContDiff ℝ ∞ fun x : X => classicalGradient v x β :=
    contDiff_euclidean.mp (Elliptic.ScalarChart.Inverse.gradient_smooth hv) β
  have hc (α : Fin 3) : (fun x : X =>
      euclideanOperator (fluxMatrix ρ G (t,x)) (classicalGradient v x) α) =
        fun x => ∑ β, ρ (t,x) * G α β (t,x) * classicalGradient v x β := rfl
  have hW : ContDiff ℝ ∞ fun x : X =>
      euclideanOperator (fluxMatrix ρ G (t,x)) (classicalGradient v x) := by
    refine contDiff_euclidean.mpr fun α => ?_
    rw [hc α]
    exact ContDiff.sum fun β _ => (hq α β).mul (hg β)
  refine ⟨hW,funext fun x => ?_⟩
  have hd (α : Fin 3) : fderiv ℝ (fun x : X =>
      euclideanOperator (fluxMatrix ρ G (t,x)) (classicalGradient v x)) x (axis α) α =
        ∑ β, (S.dx α (fun z => ρ z * G α β z) (t,x) * classicalGradient v x β +
          ρ (t,x) * G α β (t,x) * classicalGradient (classicalGradient v) x α β) := by
    have h₁ := ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) α : X →L[ℝ] ℝ).hasFDerivAt.comp x
      (hW.differentiable (by simp) x).hasFDerivAt).fderiv
    refine (DFunLike.congr_fun h₁ (axis α)).symm.trans ?_
    change fderiv ℝ (fun x : X =>
      euclideanOperator (fluxMatrix ρ G (t,x)) (classicalGradient v x) α) x (axis α) = _
    rw [hc α]
    have h₂ : HasFDerivAt (fun x : X => ∑ β, ρ (t,x) * G α β (t,x) * classicalGradient v x β)
        (∑ β, ((ρ (t,x) * G α β (t,x)) • fderiv ℝ (fun x : X => classicalGradient v x β) x +
          classicalGradient v x β • fderiv ℝ (fun x : X => ρ (t,x) * G α β (t,x)) x)) x :=
      HasFDerivAt.fun_sum fun β _ => ((hq α β).differentiable (by simp) x).hasFDerivAt.mul
        ((hg β).differentiable (by simp) x).hasFDerivAt
    rw [h₂.fderiv,_root_.sum_apply]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h₃ := congrFun (Slab.slice_part ht (C.entry_smooth α β) α) x
    have h₄ : fderiv ℝ (fun x : X => classicalGradient v x β) x (axis α) =
        classicalGradient (classicalGradient v) x α β :=
      (Elliptic.ScalarChart.classical_hessian_entry hv x α β).symm
    change ρ (t,x) * G α β (t,x) * fderiv ℝ (fun x : X => classicalGradient v x β) x (axis α) +
      classicalGradient v x β * fderiv ℝ (fun x : X => ρ (t,x) * G α β (t,x)) x (axis α) = _
    rw [h₄,show fderiv ℝ (fun x : X => ρ (t,x) * G α β (t,x)) x (axis α) = _ from h₃]
    ring
  rw [LeafEquation.flatDiv,sliceOp]
  simp only [hd,Finset.sum_add_distrib]
  rw [add_comm,mul_add,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => mul_assoc _ _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.sum_mul,C.divergence β _ (S.mem t ht x),mul_assoc]

/-- The energy test for a function of x with the coefficients at time t. -/
theorem slice_energy (h₆ : MemLp v 6 volume)
    (h₁ : ∀ γ, MemLp (fun x => classicalGradient v x γ) 2 volume)
    (h : MemLp (sliceOp G b t v) (42/41) volume) (h' : MemLp (sliceOp G b t v) (6/5) volume) :
    eLpNorm v (42/13) volume + eLpNorm (classicalGradient v) (14/9) volume ≤
      ENNReal.ofReal (testBound ℓ) * (ENNReal.ofReal κ * eLpNorm (sliceOp G b t v) (42/41) volume)
    := by
  obtain ⟨hW,hd⟩ := C.flux_divergence ht hv
  have hρ : Measurable fun x : X => ρ (t,x) := Slab.slice_measurable ht C.smooth_ρ
  have hb (x : X) : ‖ρ (t,x) * sliceOp G b t v x‖ ≤ κ * ‖sliceOp G b t v x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (C.density t ht x) (norm_nonneg _)
  have hn (p : ℝ≥0∞) : eLpNorm (fun x => ρ (t,x) * sliceOp G b t v x) p volume ≤
      ENNReal.ofReal κ * eLpNorm (sliceOp G b t v) p volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall hb) p
  have hm {p : ℝ≥0∞} (h : MemLp (sliceOp G b t v) p volume) :
      MemLp (fun x => ρ (t,x) * sliceOp G b t v x) p volume :=
    ⟨hρ.aestronglyMeasurable.mul h.1,(hn p).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)⟩
  have E : Tested ℓ L (fun x => fluxMatrix ρ G (t,x)) v fun x => ρ (t,x) * sliceOp G b t v x :=
    { pos := C.pos
      measurable := fun α β => Slab.slice_measurable ht (C.entry_smooth α β)
      lower := C.lower t ht
      upper := C.upper t ht
      smooth := hv
      six := h₆
      two := gradient_memLp hv one_le_two h₁
      source := hm h'
      weak := fun φ hφ hk => by
        rw [LeafEquation.parts hW hφ hk,hd] }
  exact (exterior_paths E (.inr ⟨rfl,rfl,rfl⟩) (hm h)).trans (mul_le_mul_right (hn _) _)

end Flux

/-- The operator on a slice of a field. -/
theorem sliceOp_slice {S : Slab} {G : Fin 3 → Fin 3 → Event → ℝ} {b : Fin 3 → Event → ℝ}
    {Z : Event → ℝ} (hZ : ChartSmooth S.Ω Z) {t : ℝ} (ht : t ∈ S.J) :
    sliceOp G b t (fun x => Z (t,x)) = fun x => S.op G b Z (t,x) := by
  funext x
  simp only [sliceOp,Slab.op,Slab.slice_gradient ht hZ,Slab.slice_hessian ht hZ]

/-- The operator at time t on a difference of slices. -/
theorem sliceOp_diff {S : Slab} {G : Fin 3 → Fin 3 → Event → ℝ} {b : Fin 3 → Event → ℝ}
    {Z : Event → ℝ} (hZ : ChartSmooth S.Ω Z) {s t : ℝ} (hs : s ∈ S.J) (ht : t ∈ S.J) :
    sliceOp G b t (fun x => Z (s,x) - Z (t,x)) = fun x =>
      S.op G b Z (s,x) - S.op G b Z (t,x) -
        (∑ α, ∑ β, (G α β (s,x) - G α β (t,x)) * S.dx α (S.dx β Z) (s,x) +
          ∑ β, (b β (s,x) - b β (t,x)) * S.dx β Z (s,x)) := by
  funext x
  obtain ⟨-,hg,hh⟩ := slice_diff hZ hs ht
  simp only [sliceOp,Slab.op,fun γ => congrFun (hg γ) x,fun α β => congrFun (hh α β) x,sub_mul,
    mul_sub,Finset.sum_sub_distrib]
  ring

variable {D : Type*} {S : D → Slab} {ℓ L κ : ℝ} {ρ : D → Event → ℝ}
  {G : D → Fin 3 → Fin 3 → Event → ℝ} {b : D → Fin 3 → Event → ℝ} {Z : D → Event → ℝ}

/-- The source of a difference is a path that vanishes at the base time. -/
theorem source_path {p q : ℝ≥0∞} (he : q⁻¹ + 2⁻¹ = p⁻¹) (hp : 1 ≤ p) (hq : 1 ≤ q) {d : D}
    {t : ℝ} (ht : t ∈ (S d).J)
    (hG : ∀ α β, LpPath (S d).J q volume fun s (x : X) => G d α β (s,x) - G d α β (t,x))
    (hb : ∀ β, Unif S q fun d => b d β) (hZ : ChartSmooth (S d).Ω (Z d))
    (h₁ : ∀ γ, Unif S 2 fun d => (S d).dx γ (Z d))
    (h₂ : ∀ α β, Unif S 2 fun d => (S d).dx α ((S d).dx β (Z d)))
    (hH : Unif S p fun d => (S d).op (G d) (b d) (Z d)) :
    LpPath (S d).J p volume (fun s => sliceOp (G d) (b d) t fun x => Z d (s,x) - Z d (t,x)) ∧
      Tendsto (fun s => eLpNorm (sliceOp (G d) (b d) t fun x => Z d (s,x) - Z d (t,x)) p volume)
        (𝓝[(S d).J] t) (𝓝 0) := by
  have fixed {r : ℝ≥0∞} {F : D → Event → ℝ} (h : Unif S r F) :
      LpPath (S d).J r volume fun _ (x : X) => F d (t,x) :=
    path_fixed ((h.path d).borel t ht) ((h.path d).finite t ht)
  have hP : LpPath (S d).J p volume
      fun s => sliceOp (G d) (b d) t fun x => Z d (s,x) - Z d (t,x) := by
    refine path_congr (path_sub hp (path_sub hp (hH.path d) (fixed hH)) (path_add hp
      (path_sum Finset.univ hp fun α _ => path_sum Finset.univ hp fun β _ =>
        path_mul he hp (hG α β) ((h₂ α β).path d))
      (path_sum Finset.univ hp fun β _ => path_mul he hp
        (path_sub hq ((hb β).path d) (fixed (hb β))) ((h₁ β).path d)))) fun s hs => ?_
    exact (sliceOp_diff hZ hs ht).symm
  refine ⟨hP,(hP.continuous t ht).congr fun s => ?_⟩
  have h₀ : (sliceOp (G d) (b d) t fun x => Z d (t,x) - Z d (t,x)) = 0 := by
    rw [sliceOp_diff hZ ht ht]
    funext x
    simp
  rw [h₀,sub_zero]

/-- **Step 3.** A family with values in `L⁶`, two derivatives in `L²` and source in `L^{42/41}` and
`L^{6/5}` is controlled in `L^{42/13}`, and its gradient in `L^{14/9}`. -/
theorem Unif.energy (C : ∀ d, Flux (S d) ℓ L κ (ρ d) (G d) (b d))
    (hG : ∀ q : ℝ≥0∞, 2 ≤ q → ∀ α β d, ∀ t ∈ (S d).J,
      LpPath (S d).J q volume fun s (x : X) => G d α β (s,x) - G d α β (t,x))
    (hb : ∀ β, Unif S (21/10) fun d => b d β) (hb' : ∀ β, Unif S 3 fun d => b d β)
    (hZ : ∀ d, ChartSmooth (S d).Ω (Z d)) (h₆ : Unif S 6 Z)
    (h₁ : ∀ γ, Unif S 2 fun d => (S d).dx γ (Z d))
    (h₂ : ∀ α β, Unif S 2 fun d => (S d).dx α ((S d).dx β (Z d)))
    (hH : Unif S (42/41) fun d => (S d).op (G d) (b d) (Z d))
    (hH' : Unif S (6/5) fun d => (S d).op (G d) (b d) (Z d)) :
    Unif S (42/13) Z ∧ ∀ γ, Unif S (14/9) fun d => (S d).dx γ (Z d) := by
  have e₁ : (21/10 : ℝ≥0∞)⁻¹ + 2⁻¹ = (42/41)⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have e₂ : (3 : ℝ≥0∞)⁻¹ + 2⁻¹ = (6/5)⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have le {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : a.toReal ≤ b.toReal) : a ≤ b :=
    (ENNReal.toReal_le_toReal ha hb).mp h
  have o₁ : (1 : ℝ≥0∞) ≤ 42/41 := le (by simp) (by finiteness) (by norm_num)
  have o₂ : (1 : ℝ≥0∞) ≤ 6/5 := le (by simp) (by finiteness) (by norm_num)
  have o₃ : (2 : ℝ≥0∞) ≤ 21/10 := le (by simp) (by finiteness) (by norm_num)
  have o₄ : (2 : ℝ≥0∞) ≤ 3 := by norm_num
  let c : ℝ≥0 := (testBound ℓ).toNNReal * κ.toNNReal
  have hc (d : D) {t : ℝ} (ht : t ∈ (S d).J) {v : X → ℝ} (hv : ContDiff ℝ ∞ v)
      (h₆ : MemLp v 6 volume) (h₁ : ∀ γ, MemLp (fun x => classicalGradient v x γ) 2 volume)
      (h : MemLp (sliceOp (G d) (b d) t v) (42/41) volume)
      (h' : MemLp (sliceOp (G d) (b d) t v) (6/5) volume) :
      eLpNorm v (42/13) volume ≤ c * eLpNorm (sliceOp (G d) (b d) t v) (42/41) volume ∧
      ∀ γ, eLpNorm (fun x => classicalGradient v x γ) (14/9) volume ≤
        c * eLpNorm (sliceOp (G d) (b d) t v) (42/41) volume := by
    have hh := (C d).slice_energy ht hv h₆ h₁ h h'
    rw [← mul_assoc] at hh
    refine ⟨?_,fun γ => ?_⟩
    · rw [ENNReal.coe_mul]
      exact le_self_add.trans hh
    · rw [ENNReal.coe_mul]
      exact (eLpNorm_mono fun x => PiLp.norm_apply_le _ γ).trans (le_add_self.trans hh)
  obtain ⟨K,hK⟩ := hH.bound
  have bound (d : D) (t : ℝ) (ht : t ∈ (S d).J) :
      eLpNorm (fun x : X => Z d (t,x)) (42/13) volume ≤ (c * K : ℝ≥0) ∧
      ∀ γ, eLpNorm (fun x : X => (S d).dx γ (Z d) (t,x)) (14/9) volume ≤ (c * K : ℝ≥0) := by
    have hs := sliceOp_slice (G := G d) (b := b d) (hZ d) ht
    have hh := hc d ht (Slab.slice_smooth ht (hZ d)) (h₆.memLp ht)
      (fun γ => by rw [slice_first (hZ d) ht]; exact (h₁ γ).memLp ht)
      (by rw [hs]; exact hH.memLp ht) (by rw [hs]; exact hH'.memLp ht)
    simp only [slice_first (hZ d) ht,hs] at hh
    rw [ENNReal.coe_mul]
    exact ⟨hh.1.trans (mul_le_mul_right (hK d t ht) _),fun γ =>
      (hh.2 γ).trans (mul_le_mul_right (hK d t ht) _)⟩
  have small (d : D) (t : ℝ) (ht : t ∈ (S d).J) : Tendsto (fun s => c * eLpNorm
      (sliceOp (G d) (b d) t fun x => Z d (s,x) - Z d (t,x)) (42/41) volume)
        (𝓝[(S d).J] t) (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (source_path e₁ o₁ (one_le_two.trans o₃) ht
      (fun α β => hG _ o₃ α β d t ht) hb (hZ d) h₁ h₂ hH).2 (Or.inr (ENNReal.coe_ne_top (r := c)))
    rwa [mul_zero] at h
  have diff (d : D) (t : ℝ) (ht : t ∈ (S d).J) (s : ℝ) (hs : s ∈ (S d).J) :
      eLpNorm (fun x : X => Z d (s,x) - Z d (t,x)) (42/13) volume ≤ c * eLpNorm
        (sliceOp (G d) (b d) t fun x => Z d (s,x) - Z d (t,x)) (42/41) volume ∧
      ∀ γ, eLpNorm (fun x : X => (S d).dx γ (Z d) (s,x) - (S d).dx γ (Z d) (t,x)) (14/9) volume ≤
        c * eLpNorm (sliceOp (G d) (b d) t fun x => Z d (s,x) - Z d (t,x)) (42/41) volume := by
    obtain ⟨hv,hg,-⟩ := slice_diff (hZ d) hs ht
    have p₁ := (source_path e₁ o₁ (one_le_two.trans o₃) ht (fun α β => hG _ o₃ α β d t ht) hb
      (hZ d) h₁ h₂ hH).1
    have p₂ := (source_path e₂ o₂ (one_le_two.trans o₄) ht (fun α β => hG _ o₄ α β d t ht) hb'
      (hZ d) h₁ h₂ hH').1
    have hh := hc d ht hv (h₆.memLp_sub hs ht)
      (fun γ => by rw [hg]; exact (h₁ γ).memLp_sub hs ht)
      ⟨(p₁.borel s hs).aestronglyMeasurable,p₁.finite s hs⟩
      ⟨(p₂.borel s hs).aestronglyMeasurable,p₂.finite s hs⟩
    simpa only [hg] using hh
  constructor
  · refine ⟨fun d => ⟨fun t ht => Slab.slice_measurable ht (hZ d),fun t ht =>
      (bound d t ht).1.trans_lt ENNReal.coe_lt_top,fun t ht => ?_⟩,c * K,fun d t ht =>
        (bound d t ht).1⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (small d t ht)
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (diff d t ht s hs).1
  · intro γ
    refine ⟨fun d => ⟨fun t ht => Slab.slice_measurable ht (Slab.der_smooth (hZ d)),fun t ht =>
      ((bound d t ht).2 γ).trans_lt ENNReal.coe_lt_top,fun t ht => ?_⟩,c * K,fun d t ht =>
        (bound d t ht).2 γ⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (small d t ht)
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (diff d t ht s hs).2 γ

end Curvature.Connection.Temporal.Continuity
