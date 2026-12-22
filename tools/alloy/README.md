# Local Alloy runtime

Official Alloy 6.2.0 standalone distribution:

- Release: https://github.com/AlloyTools/org.alloytools.alloy/releases/tag/v6.2.0
- Download: https://github.com/AlloyTools/org.alloytools.alloy/releases/download/v6.2.0/org.alloytools.alloy.dist.jar
- Local file: `org.alloytools.alloy.dist-6.2.0.jar`
- SHA-256: `6b8c1cb5bc93bedfc7c61435c4e1ab6e688a242dc702a394628d9a9801edb78d`

`classes/` contains locally compiled Java helper classes. The runner recompiles
`scripts/AlloyClassifier.java` automatically. JAR and helper hashes are recorded
in each classification run's manifest.
