import Curvature.Registration.BranchLocal.Local
import Curvature.Registration.InverseAgreement

/-!
# Smoothness and agreement of working branches

Lemma 32.22 (st:fd034-2:branch-local). The clock translation does
not change the time differential. In the original parameters two
branches agree by lifting the compact vertical interval to the cap.
-/

open Filter Module Set Metric Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "A₄" => 𝓘(ℝ,Model)

variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    {g' : BilinearField I' M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    (d : MatchedData p I g J t F γ I' g' J' τ)

namespace TerminalSetting
attribute [local instance] Change.charts Change.manifold

variable {d} (A : TerminalSetting d)

namespace Branch
variable {A} {a a' : ℝ} (B : Branch A a) {z : Model}

theorem sectionOn : SectionOn t A.Y B.P B.h (p.E a) := by
  let L : Model → Model := fun w => (w.1-p.lower,w.2)
  have hc : Continuous L := (continuous_fst.sub continuous_const).prodMk continuous_snd
  have hm : MapsTo L (p.E a) (graphDomain (a-p.lower) (p.upper-p.lower)
      (radius p.R p.Cb (p.upper-p.lower))) :=
    fun w hw => (domain_iff (A := A) (a := a) w).mpr hw
  refine ⟨?_,?_,fun _ => B.time,fun _ => B.value⟩
  · apply (B.graph.continuous.comp hc.continuousOn hm).congr
    intro w _
    simp only [Function.comp_apply,L,shift,sub_add_cancel,Prod.mk.eta]
  · apply (B.graph.height_continuous.comp hc.continuousOn hm).congr
    intro w _
    simp only [Function.comp_apply,L,shift,sub_add_cancel,Prod.mk.eta]

include A in
theorem relative_open (hz : z ∈ p.E a) : p.E a ∈ 𝓝[J.carrier ×ˢ (univ : Set X)] z := by
  have ho : IsOpen {w : Model | a < w.1 ∧ ‖w.2‖ < p.r w.1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_snd.norm (show Continuous (fun w : Model => p.r w.1) by
        unfold CapParameters.r
        fun_prop))
  have hm : z ∈ {w : Model | a < w.1 ∧ ‖w.2‖ < p.r w.1} := ⟨hz.1.1,hz.2⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm)] with w hw h
  have ht := hw.1
  rw [d.physical.interval,p.upper_terminal A.terminal] at ht
  exact ⟨⟨h.1,ht.2⟩,h.2⟩

theorem atPoint (hz : z ∈ p.E a) : R1At I g t A.Y A.ref.G A.ref.ν A.setup.U₁ (B.P z) := by
  have hr := B.graph.atPoint ((domain_iff (A := A) (a := a) z).mpr hz)
  simp only [shift,sub_add_cancel,Prod.mk.eta] at hr
  refine ⟨hr.mem,hr.invertible,hr.metric,?_⟩
  intro v hv
  apply hr.future v
  exact ⟨hv.1,by
    change 0 < mvfderiv I (fun q => t q - p.lower) (B.P z) v
    rw [(d.physical.translate_clock _).1]
    exact hv.2⟩

theorem local_graph : A.LocalGraph B.P B.h (p.E a) :=
  A.local_graph B.sectionOn (fun _ hz => relative_open (A := A) hz) (fun _ => B.atPoint)
    (fun _ hz => B.in_box hz)

include B in
theorem uniqueDiff : UniqueDiffOn ℝ (p.E a) := B.local_graph.uniqueDiff

theorem geometry (hz : z ∈ p.E a) :
    GraphMetric.Estimates d B.P B.h (d.reference.y.invFun ∘ A.Y) (p.E a) z :=
  B.local_graph.geometry hz (B.boost _ hz)

theorem boost_eq (hz : z ∈ p.E a) :
    Boost.value I I' g g' t τ (d.reference.y.invFun ∘ A.Y) (B.P z) =
      tilt I g t A.Y A.ref.G A.ref.ν (B.P z) :=
  B.local_graph.boost_eq _ (mem_image_of_mem _ hz)

theorem vertical_mem {s : ℝ} (hz : z ∈ p.E a) (hs : s ∈ Icc z.1 0) : (s,z.2) ∈ p.E a :=
  ⟨⟨hz.1.1.trans_le hs.1,hs.2⟩,hz.2.trans_le (add_le_add_right
    (mul_le_mul_of_nonneg_left hs.1 p.Cb_pos.le) _)⟩

theorem agreement (B' : Branch A a') (hz : z ∈ p.E a) (hz' : z ∈ p.E a') :
    B.P z = B'.P z ∧ B.h z = B'.h z := by
  let V : ℝ → Model := fun s => (s,z.2)
  have hv : Continuous V := continuous_id.prodMk continuous_const
  have hm : MapsTo V (Icc z.1 0) (p.E a) := fun _ h => vertical_mem hz h
  have hm' : MapsTo V (Icc z.1 0) (p.E a') := fun _ h => vertical_mem hz' h
  have hs : (0 : ℝ) ∈ Icc z.1 0 := ⟨hz.1.2,le_rfl⟩
  have hr : ‖z.2‖ < p.R := by
    have H : ‖z.2‖ < p.r 0 := (hm hs).2
    simpa [CapParameters.r] using H
  have H := inverse_agreement_on (F := A.Fc) isPreconnected_Icc
    (B.sectionOn.continuous.comp hv.continuousOn hm)
    (B'.sectionOn.continuous.comp hv.continuousOn hm')
    (fun _ h => (B.inverse (hm h)).trans (B'.inverse (hm' h)).symm)
    (fun s h => by
      obtain ⟨c,hc,_⟩ := B.local_graph.inverse (V s) (hm h)
      exact ⟨c.e.source,c.open_source.mem_nhds c.mem,by rw [← hc]; exact c.e.injOn⟩)
    ⟨0,hs,(B.cap z.2 hr).trans (B'.cap z.2 hr).symm⟩
  have he : B.P z = B'.P z := H (left_mem_Icc.mpr hz.1.2)
  refine ⟨he,?_⟩
  have hy := (B.value hz).symm.trans ((congrArg A.Y he).trans (B'.value hz'))
  exact congrArg (fun y : Target => y 0) hy

end Branch
end TerminalSetting
end Curvature.Registration
