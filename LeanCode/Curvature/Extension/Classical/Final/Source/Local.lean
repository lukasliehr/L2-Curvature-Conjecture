import Curvature.Extension.Classical.Residual.Derivative
import Curvature.Extension.Classical.Interior.Map
import Curvature.Extension.Classical.Interior.Read

/-!
# The source away from the support of the seed

The seed vanishes on the open exterior of the radius 5/4 ball. The
first weak derivatives of equal fields agree there, including the
derivatives of the connection and the projected second form. No claim
on the boundary sphere enters the patching argument.
-/

open Filter MeasureTheory Metric Set
open Curvature.Hilbert.ImplicitBall (pair)
open scoped ContDiff Topology Matrix.Norms.Frobenius

noncomputable section

namespace Curvature.Extension.Classical.Final

open Weighted Residual

attribute [local instance] inputSpace correctionReal pairReal sourceReal
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 700000

variable {z : Correction} {b : P} {d : Data} {c : Choices} {f : X → SourceValue}

private theorem agree_D {Ω : Region} {i : Spatial} {a b : X → ℝ}
    (ha : HasPartial i a) (hb : HasPartial i b) (he : a =ᵐ[vol Ω] b) :
    weakD i a =ᵐ[vol Ω] weakD i b :=
  (Sobolev.HasWeakDeriv.restrict ha (le_top : Ω ≤ ⊤)).eq_of_source
    (Sobolev.HasWeakDeriv.restrict hb (le_top : Ω ≤ ⊤)) he

theorem PhiRaw_local {Ω : Region} {z' : Correction} {b' : P}
    (h : WeakConstraintData z b) (h' : WeakConstraintData z' b')
    (hg : metric z b =ᵐ[vol Ω] metric z' b') (hk : joinedK z b =ᵐ[vol Ω] joinedK z' b') :
    PhiRaw z b =ᵐ[vol Ω] PhiRaw z' b' := by
  have hΓ : ∀ᵐ x ∂vol Ω, ∀ a i j, christoffel weakD (metric z b) a i j x =
      christoffel weakD (metric z' b') a i j x := by
    have hm (i j l : Spatial) := agree_D (h.metric_partial i j l) (h'.metric_partial i j l)
      (hg.fun_comp (matrixCoord j l))
    filter_upwards [hg, ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      ae_all_iff.mpr (hm i j)] with x hx hx'
    exact christoffel_congr_at hx hx'
  have he (a i j : Spatial) : christoffel weakD (metric z b) a i j =ᵐ[vol Ω]
      christoffel weakD (metric z' b') a i j := hΓ.mono fun _ hx => hx a i j
  have h₁ (i j l : Spatial) := agree_D (h.connection_first i j l) (h'.connection_first i j l)
    (he i j l)
  have h₂ (i j l : Spatial) := agree_D (h.connection_second i j l) (h'.connection_second i j l)
    (he i i l)
  have h₃ (i j l : Spatial) := agree_D (h.second_partial i j l) (h'.second_partial i j l)
    (hk.fun_comp (matrixCoord j l))
  filter_upwards [hg, hk, hΓ,
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (h₁ i j),
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (h₂ i j),
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (h₃ i j)]
      with x hx hy hz ha hb hc
  exact PhiRaw_congr_at (d := weakD) hx hy hz ha hb hc

theorem correction_small (hy : pair z b ∈ ball (0 : Input) τ) :
    z ∈ ball (0 : Correction) τ := by
  rw [mem_ball, dist_zero_right] at hy ⊢
  exact (WithLp.norm_fst_le _ (pair z b)).trans_lt hy

theorem seed_metric_outside (d : Data) (c : Choices) (z : Correction) :
    EqOn (metric z (d.seedClass c)) (metric z 0) (exterior (5/4) : Set X) := by
  intro x hx
  have hn : x ∉ tsupport (d.qFree c) :=
    fun h => (show (5/4:ℝ) < ‖x‖ from hx).not_ge
      (show ‖x‖ < 5/4 from support_narrow c (d.qFree_support c h)).le
  have he : metricField z (d.seedClass c) x = metricField z 0 x := by
    change eSym + (d.seedClass c).fst.representative x + _ =
      eSym + (0 : A Sym).representative x + _
    rw [d.seedClass_fst, image_eq_zero_of_notMem_tsupport hn, A_zero]
    rfl
  exact congrArg (fun q : Sym => entries q.val) he

theorem seed_K_outside (d : Data) (c : Choices) (z : Correction) :
    joinedK z (d.seedClass c) =ᵐ[vol (exterior (5/4))] joinedK z 0 := by
  have hz : (0 : T Sym).repr =ᵐ[volume] 0 := on_volume Space.repr_zero
  filter_upwards [ae_restrict_mem (exterior (5/4)).isOpen.measurableSet,
    ae_restrict_of_ae (d.seedClass_snd_ae c), ae_restrict_of_ae hz] with x hx hk h₀
  have hn : x ∉ tsupport (d.kFree c) :=
    fun h => (show (5/4:ℝ) < ‖x‖ from hx).not_ge
      (show ‖x‖ < 5/4 from support_narrow c (d.kFree_support c h)).le
  have he : matrixField (d.seedClass c).snd.repr x = matrixField (0 : T Sym).repr x := by
    rw [matrixField, matrixField, hk, image_eq_zero_of_notMem_tsupport hn, h₀]
    rfl
  rw [joinedK, joinedK, seed_metric_outside d c z hx, he]
  rfl

theorem source_exterior (hy : pair z (d.seedClass c) ∈ ball (0 : Input) τ)
    (hr : RepresentsY (F (pair z (d.seedClass c))) f) :
    f =ᵐ[vol (exterior (5/4))] NRaw z := by
  have h₁ : f =ᵐ[volume] FRaw z (d.seedClass c) :=
    (Interior.field_ae hr).symm.trans (Interior.field_ae (represents_F hy))
  have h₂ : metric z (d.seedClass c) =ᵐ[vol (exterior (5/4))] metric z 0 :=
    (ae_restrict_mem (exterior (5/4)).isOpen.measurableSet).mono fun _ hx =>
      seed_metric_outside d c z hx
  have h₃ := PhiRaw_local (weak_data hy) (weak_data (correction_mem (correction_small hy)))
    h₂ (seed_K_outside d c z)
  have h₄ : f =ᵐ[vol (exterior (5/4))] FRaw z (d.seedClass c) := ae_restrict_of_ae h₁
  exact h₄.trans ((EventuallyEq.refl _ (L0Raw z)).sub h₃)

end Curvature.Extension.Classical.Final
