import Curvature.Geometry.Temporal.FlatChart
import Curvature.Einstein.Cauchy
import Curvature.Measure.Coarea.Boundary

/-!
# Scalar registration in a product chart

For `sc:registration:scalar-existence`, `Γ` is the connection operator
in the real time direction. The linear map has four ambient input slots
in the sense of four coordinate columns, with the time column evaluated
on the increasing physical clock direction.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Registration.Scalar

open Harmonic (X)

abbrev Domain := Temporal.Model
abbrev Target := Einstein.X
abbrev Lin := Domain →L[ℝ] Target
abbrev State := Target × Lin

structure Coefficients (T : ℝ) (D : Set X) (n : Domain → ℝ) (Γ : Domain → Domain →L[ℝ] Domain)
    (A : Target → Target) (B : Target → Target →L[ℝ] Target →L[ℝ] Target) : Prop where
  time : 0 < T
  isOpen : IsOpen D
  positive : ∀ z ∈ Icc 0 T ×ˢ D, 0 < n z
  n_germ : ∀ z ∈ Icc 0 T ×ˢ D, Coarea.ExtendsAt ∞ (Icc 0 T ×ˢ D) z n
  Γ_germ : ∀ z ∈ Icc 0 T ×ˢ D, Coarea.ExtendsAt ∞ (Icc 0 T ×ˢ D) z Γ
  A_smooth : ContDiff ℝ ∞ A
  B_smooth : ContDiff ℝ ∞ B
  A_bound : ∃ C : ℝ, ∀ x, ‖A x‖ ≤ C
  B_bound : ∃ C : ℝ, ∀ x, ‖B x‖ ≤ C

def velocity (n : Domain → ℝ) (A : Target → Target) (z : Domain) (U : State) : Target :=
  n z • A ((n z)⁻¹ • U.2 (1,0))

def rhs (n : Domain → ℝ) (Γ : Domain → Domain →L[ℝ] Domain)
    (A : Target → Target) (B : Target → Target →L[ℝ] Target →L[ℝ] Target)
    (z : Domain) (U : State) : State :=
  let v := velocity n A z U
  (v,U.2.comp (Γ z) - (B U.1 v).comp U.2)

def field (n : Domain → ℝ) (Γ : Domain → Domain →L[ℝ] Domain)
    (A : Target → Target) (B : Target → Target →L[ℝ] Target →L[ℝ] Target)
    (r : ℝ × State × X) : State := rhs n Γ A B (r.1,r.2.2) r.2.1

def terminal (n : Domain → ℝ) (T : ℝ) (Y₀ Y₁ : X → Target) (x : X) : State :=
  (Y₀ x, (ContinuousLinearMap.fst ℝ ℝ X).smulRight (n (T,x) • Y₁ x) +
    (fderiv ℝ Y₀ x).comp (ContinuousLinearMap.snd ℝ ℝ X))

theorem terminal_apply (n : Domain → ℝ) (T : ℝ) (Y₀ Y₁ : X → Target) (x : X) (a : ℝ) (u : X) :
    (terminal n T Y₀ Y₁ x).2 (a,u) = a • (n (T,x) • Y₁ x) + fderiv ℝ Y₀ x u := rfl

theorem terminal_time (n : Domain → ℝ) (T : ℝ) (Y₀ Y₁ : X → Target) (x : X) :
    (terminal n T Y₀ Y₁ x).2 (1,0) = n (T,x) • Y₁ x := by rw [terminal_apply,one_smul,map_zero,add_zero]

theorem terminal_space (n : Domain → ℝ) (T : ℝ) (Y₀ Y₁ : X → Target) (x : X) (u : X) :
    (terminal n T Y₀ Y₁ x).2 (0,u) = fderiv ℝ Y₀ x u := by rw [terminal_apply,zero_smul,zero_add]

theorem smooth_of_germs {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set V} {f : V → W}
    (hg : ∀ z ∈ U, Coarea.ExtendsAt ∞ U z f) : ContDiffOn ℝ ∞ f U := by
  intro z hz
  obtain ⟨g,D,ho,hm,hs,he⟩ := hg z hz
  apply (hs.contDiffAt (ho.mem_nhds hm)).contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hz
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm)] with y hy hw
  exact (he ⟨hy,hw⟩).symm

variable {T : ℝ} {D : Set X} {n : Domain → ℝ} {Γ : Domain → Domain →L[ℝ] Domain}
    {A : Target → Target} {B : Target → Target →L[ℝ] Target →L[ℝ] Target}
    (h : Coefficients T D n Γ A B)

theorem field_smooth_on {U : Set Domain} (hn : ContDiffOn ℝ ∞ n U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hp : ∀ z ∈ U, 0 < n z)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiffOn ℝ ∞ (field n Γ A B) {r : ℝ × State × X | (r.1,r.2.2) ∈ U} := by
  let V := {r : ℝ × State × X | (r.1,r.2.2) ∈ U}
  let π := fun r : ℝ × State × X => (r.1,r.2.2)
  have hc : ContDiff ℝ ∞ π := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hm : MapsTo π V U := fun _ hz => hz
  have hn' := hn.comp hc.contDiffOn hm
  have hΓ' := hΓ.comp hc.contDiffOn hm
  have hL : ContDiffOn ℝ ∞ (fun r : ℝ × State × X => r.2.1.2) V := by fun_prop
  have hY : ContDiffOn ℝ ∞ (fun r : ℝ × State × X => r.2.1.1) V := by fun_prop
  have hv : ContDiffOn ℝ ∞ (fun r : ℝ × State × X => velocity n A (π r) r.2.1) V :=
    hn'.smul (hA.comp_contDiffOn ((hn'.inv (fun _ hz => (hp _ (hm hz)).ne')).smul
      (hL.clm_apply (contDiffOn_const (c := ((1:ℝ),(0:X)))))))
  exact hv.prodMk ((hL.clm_comp hΓ').sub (((hB.comp_contDiffOn hY).clm_apply hv).clm_comp hL))

namespace Coefficients

include h

theorem n_smooth : ContDiffOn ℝ ∞ n (Icc 0 T ×ˢ D) := smooth_of_germs h.n_germ

theorem Γ_smooth : ContDiffOn ℝ ∞ Γ (Icc 0 T ×ˢ D) := smooth_of_germs h.Γ_germ

theorem field_smooth : ContDiffOn ℝ ∞ (field n Γ A B) (Icc 0 T ×ˢ univ ×ˢ D) :=
  (field_smooth_on h.n_smooth h.Γ_smooth h.positive h.A_smooth h.B_smooth).mono
    fun _ hz => ⟨hz.1,hz.2.2⟩

theorem terminal_smooth {Y₀ Y₁ : X → Target} (h₀ : ContDiffOn ℝ ∞ Y₀ D)
    (h₁ : ContDiffOn ℝ ∞ Y₁ D) : ContDiffOn ℝ ∞ (terminal n T Y₀ Y₁) D := by
  have hn : ContDiffOn ℝ ∞ (fun x => n (T,x)) D :=
    h.n_smooth.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hx => ⟨right_mem_Icc.mpr h.time.le,hx⟩)
  let hF := (ContinuousLinearMap.fst ℝ ℝ X).smulRightL ℝ Domain Target
  exact h₀.prodMk ((hF.contDiff.comp_contDiffOn (hn.smul h₁)).add
    ((h₀.fderiv_of_isOpen h.isOpen (m := ∞) (by simp)).clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ X))))

end Coefficients
end Curvature.Registration.Scalar
