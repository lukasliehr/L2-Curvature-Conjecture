import Curvature.WaveAtlas.CausalClock.Pieces

/-!
# Clock parametrization of causal curves

Lemma `st:fm203-2:causal-clock`. The chosen map is an increasing
homeomorphism onto the full clock image. Both descriptions of the
endpoint tests use precisely the same curve values and one-sided
limits. The curve domain may have infinite or unattained ends.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Causal

namespace Increasing

variable {M : Type*} [TopologicalSpace M] {γ : ℝ → M}
    {D : Time.Domain} {f : ℝ → ℝ} (h : Increasing D f) {x : ℝ}

theorem first (hx : x ∈ D.carrier) :
    IsLeast h.image.carrier (f x) ↔ IsLeast D.carrier x := by
  constructor
  · intro hm
    exact ⟨hx,fun y hy => (h.strict.le_iff_le hx hy).mp (hm.2 (mem_image_of_mem _ hy))⟩
  · intro hm
    refine ⟨mem_image_of_mem _ hx,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact h.strict.monotoneOn hx hv (hm.2 hv)

theorem last (hx : x ∈ D.carrier) :
    IsGreatest h.image.carrier (f x) ↔ IsGreatest D.carrier x := by
  constructor
  · intro hm
    exact ⟨hx,fun y hy => (h.strict.le_iff_le hy hx).mp (hm.2 (mem_image_of_mem _ hy))⟩
  · intro hm
    refine ⟨mem_image_of_mem _ hx,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact h.strict.monotoneOn hv hx (hm.2 hv)

theorem lower_limit (p : M) :
    Tendsto (fun v : h.image => (γ ∘ h.inverse) v.val) atBot (𝓝 p) ↔
      Tendsto (fun x : D => γ x.val) atBot (𝓝 p) := by
  rw [← h.iso.map_atBot,tendsto_map'_iff]
  simp only [Function.comp_def,h.iso_val,h.left (Subtype.property _)]

theorem upper_limit (p : M) :
    Tendsto (fun v : h.image => (γ ∘ h.inverse) v.val) atTop (𝓝 p) ↔
      Tendsto (fun x : D => γ x.val) atTop (𝓝 p) := by
  rw [← h.iso.map_atTop,tendsto_map'_iff]
  simp only [Function.comp_def,h.iso_val,h.left (Subtype.property _)]

theorem lower (B : Set M) :
    Lower B h.image (γ ∘ h.inverse) ↔ Lower B D γ := by
  unfold Lower
  simp only [h.lower_limit]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨v,hv,hB⟩
    obtain ⟨u,hu,rfl⟩ := hv.1
    exact ⟨u,(h.first hu).mp hv,by simpa only [Function.comp_apply,h.left hu] using hB⟩
  · rintro ⟨u,hu,hB⟩
    exact ⟨f u,(h.first hu.1).mpr hu,by simpa only [Function.comp_apply,h.left hu.1]⟩

theorem upper (B : Set M) :
    Upper B h.image (γ ∘ h.inverse) ↔ Upper B D γ := by
  unfold Upper
  simp only [h.upper_limit]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨v,hv,hB⟩
    obtain ⟨u,hu,rfl⟩ := hv.1
    exact ⟨u,(h.last hu).mp hv,by simpa only [Function.comp_apply,h.left hu] using hB⟩
  · rintro ⟨u,hu,hB⟩
    exact ⟨f u,(h.last hu.1).mpr hu,by simpa only [Function.comp_apply,h.left hu.1]⟩

theorem inextendible (B : Set M) :
    Inextendible B h.image (γ ∘ h.inverse) ↔ Inextendible B D γ :=
  ⟨fun he => ⟨(h.lower B).mp he.lower,(h.upper B).mp he.upper⟩,
   fun he => ⟨(h.lower B).mpr he.lower,(h.upper B).mpr he.upper⟩⟩

end Increasing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {γ : ℝ → M} {D : Time.Domain} {t : M → ℝ}
    [FiniteDimensional ℝ E] [IsManifold I 1 M]

theorem Curve.causal_clock (hg : SmoothMetric I g) (ht : ContMDiff I 𝓘(ℝ,ℝ) 1 t)
    (hn : ∀ p, clockSquare I g t p < 0) (h : Curve I g (normal I g t) D γ) :
    ∃ (R : Time.Domain) (e : D ≃ₜ R) (c : ℝ → M),
      R.carrier = (t ∘ γ) '' D.carrier ∧ StrictMono e ∧
      (∀ u : D, (e u).val = t (γ u.val) ∧ c (e u).val = γ u.val) ∧
      Curve I g (normal I g t) R c ∧ (∀ v ∈ R.carrier, t (c v) = v) ∧
      (∀ p : M, Tendsto (fun v : R => c v.val) atBot (𝓝 p) ↔
        Tendsto (fun u : D => γ u.val) atBot (𝓝 p)) ∧
      (∀ p : M, Tendsto (fun v : R => c v.val) atTop (𝓝 p) ↔
        Tendsto (fun u : D => γ u.val) atTop (𝓝 p)) ∧
      (∀ B : Set M, Inextendible B R c ↔ Inextendible B D γ) := by
  let e := h.increasing hg ht hn
  exact ⟨e.image,e.homeo,γ ∘ e.inverse,rfl,e.iso.strictMono,
    fun u => ⟨rfl,congrArg γ (e.left u.property)⟩,h.parametrize hg ht hn e,
    fun _ hv => e.right hv,e.lower_limit,e.upper_limit,e.inextendible⟩

end Curvature.Causal
