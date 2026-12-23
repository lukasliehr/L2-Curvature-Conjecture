import Curvature.Connection.Entries
import Curvature.Connection.Temporal.NormalProduct

/-!
# Connection entries in the coordinates of a normal product

For `st:fd038-2:potential-array`. The lowered entries of the connection are smooth functions of the
product coordinates. The coordinate divergence of a frame field is a spatial trace of these entries,
and the time derivative of a frame field is given by the second fundamental form and `A₀`.
-/

open Filter Module Set Manifold IsManifold Matrix
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Connection.Temporal

open Harmonic (X)
open Chart (Form)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Sobolev (axis)

local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- Mixed derivatives within a set with dense interior commute. -/
theorem mixed_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set Event}
    {f : Event → F} (hf : ChartSmooth Ω f) (hu : UniqueDiffOn ℝ Ω) {z : Event} (hz : z ∈ Ω)
    (hc : z ∈ closure (interior Ω)) (u v : Event) :
    fderivWithin ℝ (fun y => fderivWithin ℝ f Ω y u) Ω z v =
      fderivWithin ℝ (fun y => fderivWithin ℝ f Ω y v) Ω z u := by
  have h (w w' : Event) : fderivWithin ℝ (fun y => fderivWithin ℝ f Ω y w) Ω z w' =
      fderivWithin ℝ (fderivWithin ℝ f Ω) Ω z w' w := by
    have h' := ((hf.deriv hu).has hz).clm_apply (hasFDerivWithinAt_const w z Ω)
    rw [h'.fderivWithin (hu z hz)]
    simp
  rw [h,h]
  refine (hf.smoothOn z hz).isSymmSndFDerivWithinAt ?_ hu hc hz v u
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2

namespace ProductChart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t} {Ω : Set Event} (P : ProductChart C Ω)

/-- The coordinate components of the frame. -/
def fields : Fin 4 → Event → Event :=
  Fin.cons (fun z => ((P.n z)⁻¹,0)) fun i z => (0,P.frame i z)

theorem fields_zero (z : Event) : P.fields 0 z = ((P.n z)⁻¹,(0:X)) := rfl

theorem fields_succ (i : Fin 3) (z : Event) : P.fields i.succ z = ((0:ℝ),P.frame i z) := rfl

theorem fields_smooth (μ : Fin 4) : ChartSmooth Ω (P.fields μ) := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact (P.smooth_n.inv fun z hz => (P.n_pos hz).ne').pair (.const 0)
  · exact (ChartSmooth.const 0).pair (P.smooth_frame i)

theorem e_fields (μ : Fin 4) : C.e μ = P.pull (P.fields μ) := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact P.e_zero_eq
  · exact P.e_succ_eq i

theorem dι_e (μ : Fin 4) (p : M) : P.dι p (C.e μ p) = P.fields μ (P.map p) := by
  rw [P.e_fields,P.dι_pull]

/-- The lowered entries `(A_μ)_{αβ}` in the product coordinates. -/
def entry (μ α β : Fin 4) (z : Event) : ℝ :=
  P.form z (fderivWithin ℝ (P.fields β) Ω z (P.fields μ z)) (P.fields α z) +
    P.koszul z (P.fields μ z) (P.fields β z) (P.fields α z)

theorem entry_eq (μ α β : Fin 4) (p : M) :
    lower (C.A μ p) α β = P.entry μ α β (P.map p) := by
  refine (C.lower_Aform p _ α β).trans ?_
  rw [P.e_fields β,P.derivative_pull (P.fields_smooth β),P.dι_e,P.dι_e]
  rfl

theorem koszul_smooth {u v w : Event → Event} (hu : ChartSmooth Ω u) (hv : ChartSmooth Ω v)
    (hw : ChartSmooth Ω w) : ChartSmooth Ω fun z => P.koszul z (u z) (v z) (w z) := by
  have hh : ChartSmooth Ω P.dh := P.smooth_h.deriv P.unique
  have hn : ChartSmooth Ω P.dn := P.smooth_n.deriv P.unique
  have s {f : Event → Event} (hf : ChartSmooth Ω f) : ChartSmooth Ω fun z => (f z).2 :=
    hf.map contDiff_snd
  have r {f : Event → Event} (hf : ChartSmooth Ω f) : ChartSmooth Ω fun z => (f z).1 :=
    hf.map contDiff_fst
  have k {f f' f'' : Event → Event} (h : ChartSmooth Ω f) (h' : ChartSmooth Ω f')
      (h'' : ChartSmooth Ω f'') : ChartSmooth Ω fun z => P.dh z (f z) (f' z).2 (f'' z).2 :=
    ((hh.eval h).eval (s h')).eval (s h'')
  exact ((ChartSmooth.const _).mul (((k hu hv hw).add (k hv hu hw)).sub (k hw hu hv))).sub
    (P.smooth_n.mul (((((hn.eval hu).mul (r hv)).mul (r hw)).add
      (((hn.eval hv).mul (r hu)).mul (r hw))).sub (((hn.eval hw).mul (r hu)).mul (r hv))))

theorem entry_smooth (μ α β : Fin 4) : ChartSmooth Ω (P.entry μ α β) :=
  ((P.form_smooth.eval ((P.fields_smooth β).along P.unique (P.fields_smooth μ))).eval
    (P.fields_smooth α)).add
      (P.koszul_smooth (P.fields_smooth μ) (P.fields_smooth β) (P.fields_smooth α))

section Pointwise

variable {z : Event} (hz : z ∈ Ω)
include hz

theorem fields_deriv (j : Fin 3) (v : Event) :
    fderivWithin ℝ (P.fields j.succ) Ω z v = ((0:ℝ),fderivWithin ℝ (P.frame j) Ω z v) := by
  have h := (hasFDerivWithinAt_const (0:ℝ) z Ω).prodMk ((P.smooth_frame j).has hz)
  exact DFunLike.congr_fun (h.fderivWithin (P.unique z hz)) v

/-- The trace of a bilinear form in the frame. -/
theorem form_trace (B : Form X) :
    ∑ m, B (P.frame m z) (P.frame m z) = (P.inv z * entriesL B).trace := by
  rw [← P.columns_inverse hz,Matrix.mul_assoc,Matrix.trace_mul_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact (P.columns_conj B z m m).symm

/-- The trace of a linear map in the frame. -/
theorem linear_trace (L : X →L[ℝ] X) :
    ∑ m, P.h z (L (P.frame m z)) (P.frame m z) = ∑ a, L (axis a) a := by
  have he : entriesL ((P.h z).comp L) = (Matrix.of fun a b => L (axis a) b) * P.gram z := by
    ext i j
    rw [entriesL_apply,ContinuousLinearMap.comp_apply,Matrix.mul_apply]
    conv_lhs => rw [show L (axis i) = ∑ b, L (axis i) b • (axis b : X) from by
      ext c; simp [axis,Pi.single_apply]]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
    rfl
  refine (P.form_trace hz ((P.h z).comp L)).trans ?_
  have hu : IsUnit (P.gram z).det := (P.det_pos hz).ne'.isUnit
  rw [he,Matrix.trace_mul_comm,Matrix.mul_assoc,inv,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]
  rfl

theorem density_deriv (v : Event) : fderivWithin ℝ P.ρ Ω z v =
    1/2 * P.ρ z * (P.inv z * entriesL (P.dh z v)).trace := by
  obtain ⟨L,hL,he⟩ := Elliptic.ScalarChart.differential_density (P.gram_has hz) (P.det_pos hz)
  rw [show P.ρ = fun z => √(P.gram z).det from rfl,hL.fderivWithin (P.unique z hz),he]
  rfl

theorem entry_trace (j m : Fin 3) : P.entry m.succ m.succ j.succ z =
    P.h z (fderivWithin ℝ (P.frame j) Ω z ((0:ℝ),P.frame m z)) (P.frame m z) +
      1/2 * P.dh z ((0:ℝ),P.frame j z) (P.frame m z) (P.frame m z) := by
  rw [entry,P.fields_deriv hz,P.fields_succ,P.fields_succ,P.form_apply,koszul,
    P.dh_symm hz _ (P.frame m z) (P.frame j z)]
  ring

end Pointwise

/-- The trace `c_j = ∑_m (A_m)_{mj}`. -/
def frameDiv (j : Fin 3) (z : Event) : ℝ := ∑ m : Fin 3, P.entry m.succ m.succ j.succ z

theorem frameDiv_smooth (j : Fin 3) : ChartSmooth Ω (P.frameDiv j) :=
  ChartSmooth.sum _ fun m _ => P.entry_smooth m.succ m.succ j.succ

/-- The coordinate divergence of `ρ E_j` is `ρ c_j`. -/
theorem div_frame {z : Event} (hz : z ∈ Ω) (j : Fin 3) :
    ∑ a, fderivWithin ℝ (fun y => P.ρ y • P.frame j y) Ω z ((0:ℝ),axis a) a =
      P.ρ z * P.frameDiv j z := by
  have h := (P.ρ_smooth.has hz).fun_smul ((P.smooth_frame j).has hz)
  have hd (a : Fin 3) : fderivWithin ℝ (fun y => P.ρ y • P.frame j y) Ω z ((0:ℝ),axis a) a =
      P.ρ z * fderivWithin ℝ (P.frame j) Ω z ((0:ℝ),axis a) a +
        fderivWithin ℝ P.ρ Ω z ((0:ℝ),axis a) * P.frame j z a := by
    rw [h.fderivWithin (P.unique z hz)]
    rfl
  have hr : ∑ a, fderivWithin ℝ P.ρ Ω z ((0:ℝ),axis a) * P.frame j z a =
      fderivWithin ℝ P.ρ Ω z ((0:ℝ),P.frame j z) := by
    have he : ((0:ℝ),P.frame j z) = ∑ a, P.frame j z a • ((0:ℝ),(axis a : X)) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · rw [Prod.snd_sum]
        ext c
        simp [axis,Pi.single_apply]
    rw [he,map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul,smul_eq_mul,mul_comm]
  let L : X →L[ℝ] X :=
    (fderivWithin ℝ (P.frame j) Ω z).comp (ContinuousLinearMap.inr ℝ ℝ X)
  have hL := P.linear_trace hz L
  have hB := P.form_trace hz (P.dh z ((0:ℝ),P.frame j z))
  simp only [hd]
  rw [Finset.sum_add_distrib,hr,← Finset.mul_sum,P.density_deriv hz,← hB,frameDiv]
  simp only [P.entry_trace hz j]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have hL' : ∑ a, fderivWithin ℝ (P.frame j) Ω z ((0:ℝ),axis a) a =
      ∑ m, P.h z (fderivWithin ℝ (P.frame j) Ω z ((0:ℝ),P.frame m z)) (P.frame m z) := hL.symm
  rw [hL']
  ring

/-- `(∂ₜ E_j)·E_m = n (k_jm + (A₀)_{mj})`, with `k_jm = (A_j)_{0m}`. -/
theorem frame_time (p : M) (j m : Fin 3) :
    P.h (P.map p) (dot Ω (P.frame j) (P.map p)) (P.frame m (P.map p)) =
      P.n (P.map p) * (P.entry 0 m.succ j.succ (P.map p) + P.entry j.succ 0 m.succ (P.map p)) := by
  have hm := P.mem p
  have hn := (P.n_pos hm).ne'
  have hk : P.entry j.succ 0 m.succ (P.map p) =
      -(2 * P.n (P.map p))⁻¹ * P.dh (P.map p) ((1:ℝ),(0:X)) (P.frame j (P.map p))
        (P.frame m (P.map p)) := by
    rw [← P.entry_eq,(C.boost_entries p j m).2.2.2.2.1,← P.second_eq,Setting.k,P.e_succ_eq j,
      P.e_succ_eq m]
    rfl
  have h₁ : ((P.n (P.map p))⁻¹,(0:X)) = (P.n (P.map p))⁻¹ • ((1:ℝ),(0:X)) :=
    Prod.ext (mul_one _).symm (smul_zero _).symm
  have h₀ : P.entry 0 m.succ j.succ (P.map p) = (P.n (P.map p))⁻¹ *
      P.h (P.map p) (dot Ω (P.frame j) (P.map p)) (P.frame m (P.map p)) +
        1/2 * ((P.n (P.map p))⁻¹ * P.dh (P.map p) ((1:ℝ),(0:X)) (P.frame j (P.map p))
          (P.frame m (P.map p))) := by
    have h₂ : fderivWithin ℝ (P.frame j) Ω (P.map p) ((P.n (P.map p))⁻¹,(0:X)) =
        (P.n (P.map p))⁻¹ • dot Ω (P.frame j) (P.map p) := by
      rw [h₁,map_smul]
      rfl
    have h₃ : P.dh (P.map p) ((P.n (P.map p))⁻¹,(0:X)) =
        (P.n (P.map p))⁻¹ • P.dh (P.map p) ((1:ℝ),(0:X)) := by
      rw [h₁,map_smul]
    rw [entry,P.fields_deriv hm,P.fields_succ,P.fields_succ,P.fields_zero,P.form_apply,koszul,h₂,
      h₃]
    simp only [map_zero,_root_.zero_apply,_root_.smul_apply,smul_eq_mul,mul_zero,zero_add,
      add_zero,sub_zero,map_smul]
  rw [h₀,hk]
  field_simp
  ring

/-- The time derivative of a frame field in the frame. -/
theorem frame_dot (p : M) (j : Fin 3) : dot Ω (P.frame j) (P.map p) =
    ∑ m, (P.n (P.map p) * (P.entry 0 m.succ j.succ (P.map p) +
      P.entry j.succ 0 m.succ (P.map p))) • P.frame m (P.map p) := by
  refine (P.expand p _).trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [P.frame_time]

/-- The matrix `q^{ab} = ρ g^{ab}`. -/
def flux (z : Event) : Mat₃ := P.ρ z • P.inv z

theorem flux_smooth : ChartSmooth Ω P.flux := P.ρ_smooth.smul P.inv_smooth

/-- `∂ₜ q = 2 ρ n E k Eᵀ`. -/
theorem flux_dot (p : M) : dot Ω P.flux (P.map p) = (2 * P.ρ (P.map p) * P.n (P.map p)) •
    (P.columns (P.map p) * (Matrix.of fun i j => P.entry (Fin.succ i) 0 (Fin.succ j) (P.map p)) *
      (P.columns (P.map p))ᵀ) := by
  have hm := P.mem p
  have h := (P.ρ_smooth.has hm).fun_smul (P.inv_smooth.has hm)
  have hd : dot Ω P.flux (P.map p) =
      P.ρ (P.map p) • fderivWithin ℝ P.inv Ω (P.map p) ((1:ℝ),(0:X)) +
        fderivWithin ℝ P.ρ Ω (P.map p) ((1:ℝ),(0:X)) • P.inv (P.map p) :=
    DFunLike.congr_fun (h.fderivWithin (P.unique _ hm)) ((1:ℝ),(0:X))
  rw [hd,P.ρ_time,zero_smul,add_zero,P.inv_time,P.raised_frame,smul_smul]
  have hk : (Matrix.of fun i j => C.k i j p) =
      Matrix.of fun i j => P.entry (Fin.succ i) 0 (Fin.succ j) (P.map p) := by
    ext i j
    rw [Matrix.of_apply,Matrix.of_apply,← P.entry_eq,(C.boost_entries p i j).2.2.2.2.1]
  rw [hk]
  congr 1
  ring

end ProductChart

end Curvature.Connection.Temporal
