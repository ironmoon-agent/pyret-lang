({
  requires: [],
  nativeRequires: [],
  provides: { values: { "equiv": "tany" } },
  theModule: function(runtime, _, uri) {
    return runtime.makeModuleReturn({ "equiv": runtime.makeFunction(runtime.equiv, "equiv") }, {});
  }
})
