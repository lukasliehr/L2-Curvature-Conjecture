import Curvature.Cartan.Slab.Basic

/-!
# Obtaining the product record of a reference slab

Definition 122.7 (`st:cartan-wave:slab`). Local smooth representatives
of the forward and inverse maps suffice. The invertible derivative is
deduced from their inverse identity only over the original interval.
The final constructor specializes a maximal slab with all the given
labels; its extra hypotheses play no role in the general definition.
-/

open Filter Module Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Cartan
open Harmonic (X)
open Temporal (Leaf inclusion)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)

namespace ReferenceSlab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M}

omit [FiniteDimensional ℝ E] in
theorem level_of_embedding (s : J) (hs : ContMDiff S I ∞ (inclusion J t s))
    (hpos : IsRiemannian S (inducedField S I (inclusion J t s) g)) :
    Connection.Level I S t s.val (inclusion J t s) := by
  refine ⟨chartExtensions_of_smooth contMDiff_id,Topology.IsEmbedding.subtypeVal,hs,
    chartExtensions_of_smooth hs,?_,?_⟩
  · intro p u v huv
    by_contra hn
    have H := hpos.positive p (u-v) (sub_ne_zero.mpr hn)
    rw [inducedField_apply,map_sub,huv,sub_self,map_zero] at H
    exact lt_irrefl _ H
  · ext p
    exact ⟨by rintro ⟨x, rfl⟩; exact x.property, fun hp => ⟨⟨p,hp⟩,rfl⟩⟩

theorem of_diffeomorphism
    (hi : J.carrier = Icc a.val b) (hw : b - a.val ≤ 1) (hv : C.metric.Vacuum)
    (hn : ∀ p : M, lapse I g t p ≤ 1) (hc : C.Coulomb)
    (hs : ∀ s : J, ContMDiff S I ∞ (inclusion J t s))
    (hl : ∀ s : J, ∃ P : IsRiemannian S (inducedField S I (inclusion J t s) g),
      P.LengthComplete)
    (e : J × Leaf J t a ≃ₜ M) (he : ∀ (s : J) y, Φ (s.val,y) = e (s,y))
    (ht : ∀ s ∈ J.carrier, ∀ y, t (Φ (s,y)) = s)
    (hforward : ∀ χ ∈ IsManifold.maximalAtlas S ∞ (Leaf J t a),
      ∀ s ∈ J.carrier, ∀ y ∈ χ.source, ∀ p, Φ (s,y) ∈ (extChartAt I p).source →
        ∃ R : Temporal.LabelRep I J Φ χ p, (s,χ y) ∈ R.D)
    (hinverse : Temporal.SmoothInverse I t (fun p => (e.symm p).2))
    (hvelocity : ∀ s ∈ J.carrier, ∀ y p, Φ (s,y) ∈ (extChartAt I p).source →
      HasDerivWithinAt (fun r => extChartAt I p (Φ (r,y)))
        (chartD I p (Φ (s,y)) (normalVelocity I g t (Φ (s,y)))) J.carrier s) :
    ReferenceSlab C J a b Φ := by
  have H (s : J) := level_of_embedding s (hs s) (hl s).choose
  refine ⟨hi,hw,?_,hv,hn,H,fun s => (hl s).choose_spec,hc⟩
  have he' : (fun z : J × Leaf J t a => Φ (z.1,z.2)) = e := funext fun z => he z.1 z.2
  refine ⟨C.dim,by simp [X],C.metric,C.atlas,C.clock,C.timelike,
    he'.symm ▸ e.isEmbedding,he'.symm ▸ e.surjective,ht,?_,hvelocity⟩
  intro χ hχ s hs' x hx p hp
  obtain ⟨R,hR⟩ := hforward χ hχ s hs' x hx p hp
  have hlabel (u) (hu : u ∈ J.carrier) (y) : (e.symm (Φ (u,y))).2 = y := by
    rw [he ⟨u,hu⟩ y, e.symm_apply_apply]
  obtain ⟨G,U,ho,hm,hG,heG⟩ := hinverse χ hχ (Φ (s,x))
    (by change (e.symm (Φ (s,x))).2 ∈ χ.source; rw [hlabel s hs']; exact hx) p hp
  have hback (r : ℝ) (hr : r ∈ J.carrier) (y) (_ : y ∈ χ.source)
      (hq : Φ (r,y) ∈ (extChartAt I p).source) (hu : extChartAt I p (Φ (r,y)) ∈ U) :
      G (extChartAt I p (Φ (r,y))) = (r,χ y) := by
    simpa only [hlabel r hr, ht r hr] using (heG _ hq hu).2
  have hd : finrank ℝ (ℝ × X) = finrank ℝ E := by simp [finrank_prod, X, C.dim]
  obtain ⟨Q,hQ,_⟩ := NormalLapse.Rep.of_inverse hd R.isOpen ho R.smooth (hG.of_le (by simp))
    R.maps R.agrees hback hs' hx hR hm
  exact ⟨Q,hQ⟩

end ReferenceSlab

namespace ReferenceSlab

local notation "A" => 𝓡∂ 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a : J} {b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]

theorem of_maximalSlab [T2Space M] (h : MaximalSlab g J t a.val b o)
    (hw : b - a.val ≤ 1) (hn : ∀ p : M, lapse A g t p ≤ 1)
    (frame : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace A p))
    (orthonormal : ∀ p, Observer.LorentzFrame (g p).toBilinForm (frame p) 0)
    (first : ∀ p, frame p 0 = normal A g t p)
    (smooth : ∀ i, SmoothField A (fun p => frame p i))
    (hc : (h.toSetting frame orthonormal first smooth).Coulomb) :
    ReferenceSlab (h.toSetting frame orthonormal first smooth) J a b (h.product a) :=
  ⟨h.interval,hw,(h.product_result a).2.1,h.vacuum,hn,h.connection_level,
    fun s => (h.level s).complete,hc⟩

end ReferenceSlab
end Curvature.Cartan
