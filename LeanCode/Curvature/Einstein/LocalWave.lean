import Curvature.Einstein.LocalWave.Reduction
import Curvature.Einstein.LocalWave.Cutoff
import Curvature.Einstein.IterationSetting
import Curvature.Wave.Centered

/-!
# Four local harmonic functions with identity initial jet

Lemma 27.20 (`st:einstein-b:local-linear`). Localize the coefficients
of the twenty-component first-order system. Evolve from the central
datum backwards, then from the resulting left datum on the full
interval. The first-order equations recover the prescribed spatial
gradient and the four scalar waves.
-/

open Filter Module Set Matrix
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein

open Metric Set
open Sobolev (axis)

namespace LocalWave

def system (g : X → Sym 4) : Wave.System 3 20 where
  A₀ p := Frozen.A₀ 4 (g (spacetime p)).val
  A j p := Frozen.A 4 (g (spacetime p)).val j
  B p := lower g (spacetime p)

variable {D : Set X} {g : X → Sym 4} {T R₀ R₁ : ℝ} {K : Region}

theorem harmonic_functions (hr : 0 < R₀) (hR : R₀ < R₁) (ht : 0 < T)
    (ho : IsOpen D) (hs : spacetime '' (Icc (-T) T ×ˢ closedBall 0 R₁) ⊆ D)
    (hg : ContDiffOn ℝ ∞ g D) (hd : MapsTo g D K.carrier) :
    ∃ Z : X → X, ContDiffOn ℝ ∞ Z (spacetime '' (Ioo (-T) T ×ˢ ball 0 R₀)) ∧
      (∀ x ∈ spacetime '' (Ioo (-T) T ×ˢ ball 0 R₀), ∀ μ,
        scalarWave g (fun y => Z y μ) x = 0) ∧
      ∀ y ∈ ball 0 R₀, Z (point 0 y) = point 0 y ∧
        fderiv ℝ Z (point 0 y) (axis 0) = axis 0 := by
  let Ω := spacetime ⁻¹' D
  have hw : IsOpen Ω := ho.preimage spacetime.continuous
  have hc : Icc (-T) T ×ˢ closedBall 0 R₁ ⊆ Ω := image_subset_iff.mp hs
  have hi : Ioo (-T) T ×ˢ ball 0 R₀ ⊆ Ω :=
    (Set.prod_mono Ioo_subset_Icc_self ((ball_subset_ball hR.le).trans ball_subset_closedBall)).trans hc
  have hK {p} (hp : p ∈ Ω) : g (spacetime p) ∈ K.carrier := hd hp
  have hval : ContDiffOn ℝ ∞ (fun p => (g (spacetime p)).val) Ω :=
    (selfAdjoint.submodule ℝ (Mat 4)).subtypeL.contDiff.comp_contDiffOn
      (hg.comp spacetime.contDiff.contDiffOn (mapsTo_preimage _ _))
  have hm : MapsTo (fun p => (g (spacetime p)).val) Ω {z | IsUnit z} :=
    fun _ hp => K.unit (hK hp)
  have hreg : MapsTo g D regular := fun _ hx => K.unit (hd hx)
  obtain ⟨η,_,_,_,_,H,hη,h₀,h₁,h₂⟩ :=
    localize (system g) initial ht hr hR K.timeLower_pos K.timeLower_le_timeUpper hw hc
      ((Frozen.A₀_smooth 4).comp hval hm) (fun j => (Frozen.A_smooth 4 j).comp hval hm)
      ((lower_smooth ho hg hreg).comp spacetime.contDiff.contDiffOn (mapsTo_preimage _ _))
      (fun p _ => Frozen.A₀_selfAdjoint 4 (symm (g (spacetime p))))
      (fun j p _ => Frozen.A_selfAdjoint 4 _ j)
      (fun _ hp => K.time_bounds (hK hp) 4) initial_smooth
  obtain ⟨U,hu,hinit,hsol⟩ := H.solve hη h₀
  refine reduction (U := U) ht (hu.mono (Set.prod_mono Subset.rfl (subset_univ _)))
    (fun y hy => (hinit y).trans (h₁ y hy)) (fun _ hp => K.positive (hK (hi hp))) ?_
  intro p hp
  obtain ⟨e₀,e,eB⟩ := h₂ p hp
  have he := hsol p ⟨hp.1,trivial⟩
  simp only [e₀,e,eB] at he
  exact he

end LocalWave
end Curvature.Einstein
