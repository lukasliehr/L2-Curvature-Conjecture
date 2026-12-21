import Curvature.WaveAtlas.Transition.Basic
import Curvature.Einstein.HarmonicData
import Curvature.Einstein.EndWaves.Transfer.Slices

/-!
# Initial jet agreement of zero-shift metrics

Part of Lemma 132.23 (`st:fd203-3:local`). The time derivative of the
spatial block is specified by the initial second form. The other
entries follow from zero shift and the time component of the gauge
identity alone. The spatial labels need not be harmonic.
-/

open Filter Matrix Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology
noncomputable section

namespace Curvature.WaveAtlas.Transition.NormalMetric

open Einstein
open Sobolev (axis Domain)
open Registration.Gauge (cap cap_image)
local notation "Ω" => Einstein.NormalFlow.slab

variable {T d : ℝ} {U : Set SpatialVector} {g h : X → Sym 4} {x : SpatialVector}
    {O : Set X} {p : X}

private theorem initial_point (hT : 0 < T) (hx : x ∈ U) :
    point 0 x ∈ Ω T U :=
  Einstein.NormalFlow.point_mem.mpr ⟨⟨neg_lt_zero.mpr hT,hT⟩,hx⟩

theorem shift_derivative (hg : NormalMetric O g) (ho : IsOpen O) (hp : p ∈ O) (a : Fin 4)
    (j : Fin 3) : (jet g p a).val 0 j.succ = 0 := by
  let L := (entry 4 0 j.succ).comp (selfAdjoint.submodule ℝ (Mat 4)).subtypeL
  have he : L ∘ g =ᶠ[𝓝 p] fun _ => 0 :=
    (ho.eventually_mem hp).mono fun _ hy => hg.zero_shift hy j
  have hd := (hg.smooth.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)
  have hc := (L.hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  rw [he.fderiv_eq (𝕜 := ℝ),fderiv_fun_const] at hc
  exact DFunLike.congr_fun hc.symm (axis a)

private theorem inverse_time (hg : NormalMetric O g) (hp : p ∈ O)
    (ht : (g p).val 0 0 = -1) : (g p).val⁻¹ 0 0 = -1 := by
  have he := congrArg (fun m : Mat 4 => m 0 0)
    (Matrix.mul_nonsing_inv (g p).val (isUnit_iff_ne_zero.mpr (det_ne_zero (hg.units hp))))
  simp only [Matrix.mul_apply,Fin.sum_univ_succ (n := 3),ht,hg.zero_shift hp,
    zero_mul,Finset.sum_const_zero,add_zero,Matrix.one_apply_eq] at he
  linarith

theorem clock_identity (hg : NormalMetric O g) (ho : IsOpen O) (hp : p ∈ O)
    (ht : (g p).val 0 0 = -1) :
    0 = (-(jet g p 0).val 0 0 + ∑ i : Fin 3, (g p).val⁻¹ i.succ 0 *
        (jet g p i.succ).val 0 0) -
      (1/2:ℝ) * (-(jet g p 0).val 0 0 + ∑ i : Fin 3, ∑ j : Fin 3,
        (g p).val⁻¹ i.succ j.succ * (jet g p 0).val i.succ j.succ) := by
  have hc : C g 0 p = 0 := by
    rw [gauge_wave_coordinate (hg.units hp)]
    simp [Fin.sum_univ_succ,hg.zero_shift hp,hg.clock _ hp]
  have hs (a : Fin 4) (j : Fin 3) : (jet g p a).val j.succ 0 = 0 := by
    rw [(Einstein.symm _).apply]
    exact hg.shift_derivative ho hp a j
  rw [← hc,C,gauge_formula]
  simp only [Fin.sum_univ_succ (n := 3),hg.inverse_time hp ht,hg.shift_derivative ho hp,
    hs,mul_zero,zero_add,Finset.sum_const_zero,add_zero,neg_one_mul]

private theorem initial_value (hg : NormalMetric (Ω T U) g) (hh : NormalMetric (Ω T U) h)
    (hT : 0 < T) (hx : x ∈ U)
    (htg : (g (point 0 x)).val 0 0 = -1) (hth : (h (point 0 x)).val 0 0 = -1)
    (h₁ : spatial (g (point 0 x)).val = spatial (h (point 0 x)).val) :
    g (point 0 x) = h (point 0 x) := by
  have hp := initial_point hT hx
  apply Subtype.ext
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact htg.trans hth.symm
  · exact (hg.zero_shift hp _).trans (hh.zero_shift hp _).symm
  · rw [(Einstein.symm (g _)).apply,(Einstein.symm (h _)).apply]
    exact (hg.zero_shift hp _).trans (hh.zero_shift hp _).symm
  · exact congrFun (congrFun h₁ _) _

theorem initial_jets (hg : NormalMetric (Ω T U) g) (hh : NormalMetric (Ω T U) h)
    (hT : 0 < T) (ho : IsOpen U) (hd : closedBall 0 d ⊆ U)
    (htg : ∀ x ∈ U, (g (point 0 x)).val 0 0 = -1)
    (hth : ∀ x ∈ U, (h (point 0 x)).val 0 0 = -1)
    (h₁ : ∀ x ∈ U, spatial (g (point 0 x)).val = spatial (h (point 0 x)).val)
    (h₂ : ∀ x ∈ U, spatial (jet g (point 0 x) 0).val = spatial (jet h (point 0 x) 0).val) :
    EqOn g h (cap 0 d) ∧ EqOn (jet g) (jet h) (cap 0 d) := by
  have he (x) (hx : x ∈ U) := initial_value hg hh hT hx (htg _ hx) (hth _ hx) (h₁ _ hx)
  rw [cap_image]
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact he x (hd hx)
  rintro _ ⟨x,hx,rfl⟩
  have hu := hd hx
  have hp := initial_point hT hu
  have hs := slab_open T ho
  have hsp (i : Fin 3) : jet g (point 0 x) i.succ = jet h (point 0 x) i.succ := by
    have hc : EndWaves.Transfer.slice g 0 =ᶠ[𝓝 x] EndWaves.Transfer.slice h 0 :=
      (ho.eventually_mem hu).mono he
    rw [jet,jet,EndWaves.Transfer.slice_space
      ((hg.smooth.contDiffAt (hs.mem_nhds hp)).differentiableAt (by simp)),
      EndWaves.Transfer.slice_space
      ((hh.smooth.contDiffAt (hs.mem_nhds hp)).differentiableAt (by simp)),hc.fderiv_eq]
  funext a
  cases a using Fin.cases with
  | succ i => exact hsp i
  | zero =>
    apply Subtype.ext
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · have hga := hg.clock_identity hs hp (htg x hu)
      have hha := hh.clock_identity hs hp (hth x hu)
      have hk (i j : Fin 3) :
          (jet g (point 0 x) 0).val i.succ j.succ = (jet h (point 0 x) 0).val i.succ j.succ :=
        congrFun (congrFun (h₂ x hu) i) j
      simp only [he x hu,hsp,hk] at hga
      linarith only [hga,hha]
    · exact (hg.shift_derivative hs hp 0 _).trans (hh.shift_derivative hs hp 0 _).symm
    · rw [(Einstein.symm (jet g _ _)).apply,(Einstein.symm (jet h _ _)).apply]
      exact (hg.shift_derivative hs hp 0 _).trans (hh.shift_derivative hs hp 0 _).symm
    · exact congrFun (congrFun (h₂ x hu) _) _

end Curvature.WaveAtlas.Transition.NormalMetric
