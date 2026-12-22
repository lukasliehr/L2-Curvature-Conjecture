import Curvature.Einstein.Calculus
import Curvature.Graph.AmbientSmooth

/-!
# Time-preserving local inversion at the caps

Lemma 96.10, `st:xb-145:time-local-inverse`. Work on the open
neighbourhood of the given extension, which is already inside the
ambient coordinate domain. Restriction uses only preservation of time,
so any time set is allowed, including a singleton interval.
-/

open Set
open scoped ContDiff

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set ℝ} {W : Set (ℝ × E)} {p : ℝ × E} {F G : ℝ × E → E}

/-- The two open extensions give actual inverse maps on the prescribed
time cut. The spatial derivative is taken on the extension `G`. -/
theorem time_local_inverse (ho : IsOpen W) (hp : p ∈ W ∩ (J ×ˢ univ))
    (hg : ContDiffOn ℝ ∞ G W) (he : EqOn G F (W ∩ (J ×ˢ univ)))
    (hi : (fderiv ℝ (fun x => G (p.1,x)) p.2).IsInvertible) :
    ∃ e : OpenPartialHomeomorph (ℝ × E) (ℝ × E),
      ⇑e = (fun q => (q.1,G q)) ∧ p ∈ e.source ∧ e.source ⊆ W ∧
      (p.1,F p) ∈ e.target ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ q ∈ e.target, (e.symm q).1 = q.1) ∧
      let U := e.source ∩ (J ×ˢ univ)
      let V := e.target ∩ (J ×ˢ univ)
      let P := fun q : ℝ × E => (q.1,F q)
      EqOn e P U ∧ Graph.AmbientSmooth U V P ∧ Graph.AmbientSmooth V U e.symm ∧
        InvOn e.symm P U V := by
  obtain ⟨e,ef,hp',hs,hf,hi',ht⟩ :=
    Einstein.augmented_inverse ho hp.1 hg (by simp) hi.injective
  have htarget := e.map_source hp'
  simp only [ef,he hp] at htarget
  refine ⟨e,ef,hp',hs,htarget,hf,hi',ht,?_⟩
  intro U V P
  have hP : EqOn e P U := by
    intro q hq
    rw [ef]
    exact Prod.ext rfl (he ⟨hs hq.1,hq.2⟩)
  have hUV : MapsTo P U V := by
    intro q hq
    exact ⟨(hP hq) ▸ e.map_source hq.1,hq.2.1,mem_univ _⟩
  have hVU : MapsTo e.symm V U := by
    intro q hq
    exact ⟨e.map_target hq.1,(ht q hq.1).symm ▸ hq.2.1,mem_univ _⟩
  refine ⟨hP,⟨hUV,fun q hq => ⟨e,e.source,e.open_source,hq.1,hf,hP.mono inter_subset_left⟩⟩,
    ⟨hVU,fun q hq => ⟨e.symm,e.target,e.open_target,hq.1,hi',eqOn_refl _ _⟩⟩,?_,?_⟩
  · intro q hq
    rw [← hP hq,e.left_inv hq.1]
  · intro q hq
    rw [← hP (hVU hq),e.right_inv hq.1]

end Curvature.Optical
