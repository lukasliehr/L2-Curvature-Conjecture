import Curvature.Registration.Scalar.Flow.Basic
import Curvature.Registration.Graph
import Curvature.Registration.InverseAgreement

/-!
# Admissible branches and overlap agreement

For step 3 of `st:fe001-1:graphs`, encode the two extra inequalities
by membership in a fixed set H. Each branch has the prescribed lift
at the terminal time. Increasing radius keeps a vertical segment in
both domains, so local injectivity forces equality on the overlap.
-/

open Filter Set Metric
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration.SmallGraph

open Harmonic (X)
open Temporal (Model)
open Scalar (Target)

variable {E B M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] [TopologicalSpace M] [ChartedSpace B M]

structure Branch (I : ModelWithCorners ℝ E B) (g : BilinearField I M)
    (t : M → ℝ) (Y : M → Target) (G : Target → Chart.Form Target)
    (N₀ : Target → Target) (U₁ : Set Target) (H : Set M) (pstar : X → M)
    (b T : ℝ) (ψ : Model → M) (η : Model → ℝ) : Prop
    extends Graph I g t Y G N₀ U₁ b T (radius 4 5 T) ψ η where
  lower : b ∈ Ico 0 T
  top : ∀ x : X, ‖x‖ < 4 → ψ (T,x) = pstar x
  margin : MapsTo ψ (graphDomain b T (radius 4 5 T)) H

variable {I : ModelWithCorners ℝ E B} {g : BilinearField I M}
    {t : M → ℝ} {Y : M → Target} {G : Target → Chart.Form Target}
    {N₀ : Target → Target} {U₁ : Set Target} {H : Set M} {pstar : X → M}
    {b c T : ℝ} {ψ φ : Model → M} {η κ : Model → ℝ} {z : Model}

theorem vertical (hz : z ∈ graphDomain b T (radius 4 5 T)) :
    MapsTo (fun s => (s,z.2)) (Icc z.1 T) (graphDomain b T (radius 4 5 T)) := by
  intro s hs
  refine ⟨⟨hz.1.1.trans_le hs.1,hs.2⟩,hz.2.trans_le ?_⟩
  change radius 4 5 T z.1 ≤ radius 4 5 T s
  unfold radius
  linarith [hs.1]

theorem top_mem (h : b < T) {x : X} (hx : ‖x‖ < 4) :
    (T,x) ∈ graphDomain b T (radius 4 5 T) :=
  ⟨⟨h,le_rfl⟩,by simpa [radius] using hx⟩

theorem Branch.radius_data (h : Branch I g t Y G N₀ U₁ H pstar b T ψ η)
    (hr : 0 < radius 4 5 T 0) : Radius 4 5 b T := by
  refine ⟨by norm_num,by norm_num,h.lower,?_⟩
  unfold radius at *
  linarith [h.lower.1]

variable [T2Space M]
    (hlocal : ∀ p : M, R1At I g t Y G N₀ U₁ p → ∃ U ∈ 𝓝 p, InjOn (coordinates t Y) U)

include hlocal in
theorem agree (h : Branch I g t Y G N₀ U₁ H pstar b T ψ η)
    (k : Branch I g t Y G N₀ U₁ H pstar c T φ κ)
    (hz : z ∈ graphDomain b T (radius 4 5 T)) (hz' : z ∈ graphDomain c T (radius 4 5 T)) :
    ψ z = φ z ∧ η z = κ z := by
  have hc : Continuous (fun s : ℝ => (s,z.2)) := continuous_id.prodMk continuous_const
  have hx : ‖z.2‖ < 4 := by
    have hh := hz.2
    unfold radius at hh
    linarith [hz.1.2]
  have he : EqOn (fun s => ψ (s,z.2)) (fun s => φ (s,z.2)) (Icc z.1 T) :=
    inverse_agreement_on (F := coordinates t Y) isPreconnected_Icc
      (h.continuous.comp hc.continuousOn (vertical hz))
      (k.continuous.comp hc.continuousOn (vertical hz'))
      (fun _ hs => (h.toSectionOn.left _ (vertical hz hs)).trans
        (k.toSectionOn.left _ (vertical hz' hs)).symm)
      (fun _ hs => hlocal _ (h.toGraph.atPoint (vertical hz hs)))
      ⟨T,right_mem_Icc.mpr hz.1.2,(h.top _ hx).trans (k.top _ hx).symm⟩
  have hh : ψ z = φ z := he (left_mem_Icc.mpr hz.1.2)
  have he' := h.value z hz
  rw [hh,k.value z hz'] at he'
  exact ⟨hh,(congrArg (fun y : Target => y 0) he').symm⟩

end Curvature.Registration.SmallGraph
