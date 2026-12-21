import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Agreement of two continuous inverse branches

In `st:fd034-1:inverse-agreement` only the equal images and local
injectivity along one branch are needed. The codomain need not carry
a topology. This includes lifts on a singleton interval.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace Curvature.Registration

variable {A M Y : Type*} [TopologicalSpace A] [TopologicalSpace M] [T2Space M]
    {F : M → Y} {p q : A → M}

theorem inverse_agreement [PreconnectedSpace A] (hp : Continuous p) (hq : Continuous q)
    (he : ∀ t, F (p t) = F (q t)) (hi : ∀ t, ∃ U ∈ 𝓝 (p t), InjOn F U)
    (ha : ∃ t, p t = q t) : p = q := by
  let S := {t | p t = q t}
  have ho : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    obtain ⟨U,hu,h⟩ := hi t
    have hu' : U ∈ 𝓝 (q t) := (show p t = q t from ht) ▸ hu
    filter_upwards [hp.continuousAt.preimage_mem_nhds hu,
      hq.continuousAt.preimage_mem_nhds hu'] with s hs hs'
    exact h hs hs' (he s)
  have hc : IsClopen S := ⟨isClosed_eq hp hq,ho⟩
  have H := hc.eq_univ ha
  exact funext fun t => show t ∈ S from H.symm ▸ mem_univ t

theorem inverse_agreement_on {D : Set A} (hD : IsPreconnected D)
    (hp : ContinuousOn p D) (hq : ContinuousOn q D)
    (he : ∀ t ∈ D, F (p t) = F (q t)) (hi : ∀ t ∈ D, ∃ U ∈ 𝓝 (p t), InjOn F U)
    (ha : ∃ t ∈ D, p t = q t) : EqOn p q D := by
  letI : PreconnectedSpace D := Subtype.preconnectedSpace hD
  obtain ⟨t,ht,heq⟩ := ha
  have H := inverse_agreement (continuousOn_iff_continuous_restrict.mp hp)
    (continuousOn_iff_continuous_restrict.mp hq)
    (fun z => he z z.property) (fun z => hi z z.property) ⟨⟨t,ht⟩,heq⟩
  exact fun x hx => congrFun H ⟨x,hx⟩

theorem interval_agreement {a b : ℝ} {p q : Icc a b → M} (hp : Continuous p) (hq : Continuous q)
    (he : ∀ t, F (p t) = F (q t)) (hi : ∀ t, ∃ U ∈ 𝓝 (p t), InjOn F U)
    (ha : ∃ t, p t = q t) : p = q := by
  letI : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  exact inverse_agreement hp hq he hi ha

theorem fixed_line_agreement {a b : ℝ} {p q : Icc a b → M} {x : EuclideanSpace ℝ (Fin 3)}
    {F : M → ℝ × EuclideanSpace ℝ (Fin 3)} (hp : Continuous p) (hq : Continuous q)
    (hp' : ∀ t, F (p t) = (t.val,x)) (hq' : ∀ t, F (q t) = (t.val,x))
    (hi : ∀ t, ∃ U ∈ 𝓝 (p t), InjOn F U) (ha : ∃ t, p t = q t) : p = q :=
  interval_agreement hp hq (fun t => (hp' t).trans (hq' t).symm) hi ha

end Curvature.Registration
