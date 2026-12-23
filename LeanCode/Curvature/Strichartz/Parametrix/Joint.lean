import Curvature.Connection.Setting.Operators
import Curvature.Measure.Coarea.NullSetting.Smooth

/-!
# Spacetime derivatives of functions with a parameter

For `st:strichartz:setting`. A function which is jointly smooth in a point of the slab and a
parameter has jointly smooth derivatives along the fields of the slab, up to the time faces.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Strichartz

variable {E H M F K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace K] [TopologicalSpace N] {I' : ModelWithCorners ℝ F K}
    [ChartedSpace K N] {u : M × N → ℝ}

/-- The representative at a fixed parameter in the chart. -/
theorem fixed_representative {F' : E × F → ℝ} {D : Set (E × F)} {a p : M} {c θ ν : N}
    (R : ScalarRepresentative (I.prod I') u (a,c) (p,θ) F' D)
    (hν : ν ∈ (extChartAt I' c).source) {q : M}
    (hm : (extChartAt I a q,extChartAt I' c ν) ∈ D) :
    ScalarRepresentative I (fun q => u (q,ν)) a q (fun y => F' (y,extChartAt I' c ν))
      ((fun y => (y,extChartAt I' c ν)) ⁻¹' D) := by
  have hc : ContDiff ℝ ∞ (fun y : E => (y,extChartAt I' c ν)) := contDiff_id.prodMk contDiff_const
  refine ⟨R.isOpen.preimage hc.continuous,hm,R.smooth.comp hc.contDiffOn (mapsTo_preimage _ _),
    fun z hz hd => ?_⟩
  have he := R.agrees (z,ν)
  rw [extChartAt_prod] at he
  exact he ⟨hz,hν⟩ hd

theorem _root_.Curvature.SmoothScalar.fixed (hu : SmoothScalar (I.prod I') u) (θ : N) :
    SmoothScalar I (fun q => u (q,θ)) := by
  intro p a hp
  obtain ⟨F',D,R⟩ := hu (p,θ) (a,θ) (by rw [extChartAt_prod]; exact ⟨hp,mem_extChartAt_source θ⟩)
  have hm := R.mem
  rw [extChartAt_prod] at hm
  exact ⟨_,_,fixed_representative R (mem_extChartAt_source θ) hm⟩

/-- A function on the slab is smooth as a function on the product. -/
theorem _root_.Curvature.SmoothScalar.lift {f : M → ℝ} (hf : SmoothScalar I f) :
    SmoothScalar (I.prod I') (fun w : M × N => f w.1) := by
  rintro ⟨p,θ⟩ ⟨a,c⟩ hp
  rw [extChartAt_prod] at hp
  obtain ⟨τ,D,R⟩ := hf p a hp.1
  refine ⟨fun y => τ y.1,Prod.fst ⁻¹' D,R.isOpen.preimage continuous_fst,?_,
    R.smooth.comp contDiff_fst.contDiffOn (mapsTo_preimage _ _),?_⟩
  · rw [extChartAt_prod]
    exact R.mem
  · rintro ⟨z,ν⟩ hz hd
    rw [extChartAt_prod] at hz hd ⊢
    exact R.agrees z hz.1 hd

variable [IsManifold I ∞ M]

/-- The derivative along a field at a fixed parameter is jointly smooth. -/
theorem _root_.Curvature.SmoothScalar.partial_field (hu : SmoothScalar (I.prod I') u)
    {X : ∀ p : M, TangentSpace I p} (hX : SmoothField I X) :
    SmoothScalar (I.prod I')
      (fun w : M × N => mvfderiv I (fun q => u (q,w.2)) w.1 (X w.1)) := by
  rintro ⟨p,θ⟩ ⟨a,c⟩ hp
  have hp' := hp
  rw [extChartAt_prod] at hp'
  obtain ⟨F',D,R⟩ := hu (p,θ) (a,c) hp
  obtain ⟨Y,U,S⟩ := hX p a hp'.1
  have hm := R.mem
  rw [extChartAt_prod] at hm
  refine ⟨fun y => fderiv ℝ F' y (Y y.1,0),D ∩ Prod.fst ⁻¹' U,
    R.isOpen.inter (S.isOpen.preimage continuous_fst),?_,?_,?_⟩
  · rw [extChartAt_prod]
    exact ⟨hm,S.mem⟩
  · exact ((R.smooth.fderiv_of_isOpen R.isOpen (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).mono
      inter_subset_left).clm_apply (((S.smooth.comp contDiff_fst.contDiffOn
        (mapsTo_preimage _ _)).mono inter_subset_right).prodMk contDiffOn_const)
  · rintro ⟨z,ν⟩ hz hd
    rw [extChartAt_prod] at hz hd ⊢
    haveI : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    have hr := fixed_representative R hz.2 (q := z) hd.1
    have h₁ : mvfderiv I (fun q => u (q,ν)) z (X z) =
        fderiv ℝ (fun y => F' (y,extChartAt I' c ν)) (extChartAt I a z) (chartD I a z (X z)) :=
      DFunLike.congr_fun (hr.deriv hz.1 hd.1) (X z)
    have h₂ : HasFDerivAt (fun y => F' (y,extChartAt I' c ν))
        ((fderiv ℝ F' (extChartAt I a z,extChartAt I' c ν)).comp
          (ContinuousLinearMap.inl ℝ E F)) (extChartAt I a z) := by
      have hF := ((R.smooth.contDiffAt (R.isOpen.mem_nhds hd.1)).differentiableAt
        (by simp)).hasFDerivAt
      exact hF.comp (extChartAt I a z) (hasFDerivAt_prodMk_left _ _)
    change fderiv ℝ F' (extChartAt I a z,extChartAt I' c ν) (Y (extChartAt I a z),0) =
      mvfderiv I (fun q => u (q,ν)) z (X z)
    rw [h₁,h₂.fderiv,S.eval hz.1 hd.2]
    rfl

section Frame

variable [FiniteDimensional ℝ E] {g : BilinearField I M} {t : M → ℝ} (C : Connection.Setting I g t)

/-- The derivatives `q_α = e_α u` at a fixed parameter. -/
def frameD (u : M × N → ℝ) (α : Fin 4) (w : M × N) : ℝ :=
  Connection.D I (C.e α) (fun q => u (q,w.2)) w.1

/-- The iterated spatial derivatives `H_{ik} = e_i(e_k u)` at a fixed parameter. -/
def frameH (u : M × N → ℝ) (i k : Fin 3) (w : M × N) : ℝ :=
  Connection.D I (C.e i.succ) (fun q => frameD C u k.succ (q,w.2)) w.1

theorem frameD_smooth (hu : SmoothScalar (I.prod I') u) (α : Fin 4) :
    SmoothScalar (I.prod I') (frameD C u α) := hu.partial_field (C.smooth α)

theorem frameH_smooth (hu : SmoothScalar (I.prod I') u) (i k : Fin 3) :
    SmoothScalar (I.prod I') (frameH C u i k) :=
  (frameD_smooth C hu k.succ).partial_field (C.smooth i.succ)

end Frame

end Curvature.Strichartz
